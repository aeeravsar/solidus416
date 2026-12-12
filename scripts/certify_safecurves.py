#!/usr/bin/env python3
"""Prove or independently verify SafeCurves certificates for search results."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import partial
import json
from math import isclose, log2, pi
import multiprocessing as mp
import os
from pathlib import Path
import re
from secrets import randbelow
from shutil import which
import subprocess
import sys
from tempfile import TemporaryDirectory

from search_curve import (
    MAX_EMBEDDING_INDEX,
    MIN_DISCRIMINANT,
    P416,
    cm_discriminant,
    factor_rows,
    factorization_values,
    positive_int,
    reduce_embedding_degree,
    trial_factorization,
    verify_candidate,
    worker_pari,
    write_json,
)

MIN_RHO_BITS = 100.0
LIQUIDUS_P = (
    42307582002575910332922579714097346549017899709713998034217522710281512856295463049753891817547981643775955664749539200474189
)
ECM_BOUNDS = (50_000, 250_000, 1_000_000, 3_000_000)
BINARIES = {"yafu": "yafu", "ecm": "ecm", "cado": "cado-nfs.py"}
PARAMETERS = (
    "curve", "byte_len", "p", "k", "a", "d", "A", "B", "a24", "curve_order",
    "curve_cofactor", "twist_order", "twist_cofactor", "n", "n_twist",
    "min_twist_bits", "trace", "basepoint",
)
YAFU_FACTOR = re.compile(r"(?:PRP|P|C)[0-9]+\s*(?:=|factor:)\s*([0-9]+)\b", re.I)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def progress(message):
    print(message, file=sys.stderr, flush=True)


def checked_factors(pari, name, value, factors, *, complete=True):
    require(isinstance(factors, list), f"{name}: expected a list of [prime, exponent] pairs")
    remaining = value
    seen = set()
    for pair in factors:
        require(isinstance(pair, list) and len(pair) == 2, f"{name}: invalid factor pair")
        q, exponent = pair
        require(type(q) is int and 1 < q <= remaining and q not in seen,
                f"{name}: invalid or repeated factor {q}")
        require(type(exponent) is int and 0 < exponent < remaining.bit_length(),
                f"{name}: invalid exponent for {q}")
        power = q**exponent
        remaining, residue = divmod(remaining, power)
        require(residue == 0, f"{name}: {q}^{exponent} does not divide the remaining value")
        require(pari.isprime(q), f"{name}: {q} is not prime")
        seen.add(q)
    require(not complete or remaining == 1, f"{name}: factorization product does not match {value}")
    return remaining


def number_lines(lines):
    for line in lines:
        terms = line.split()
        if terms and all(re.fullmatch(r"[0-9]+", term) for term in terms):
            yield from map(int, terms)


def ecm_curve(binary, value, bound, sigma):
    result = subprocess.run(
        [binary, "-q", "-sigma", str(sigma), str(bound)], input=f"{value}\n",
        stdout=subprocess.PIPE, text=True,
    )
    # GMP-ECM uses the low bit for errors and other bits for factor status.
    if result.returncode < 0 or result.returncode & 1:
        raise RuntimeError(f"ecm exited with status {result.returncode}")
    return list(number_lines(result.stdout.splitlines()))


def proper_divisors(value, factors):
    return sorted({q for q in factors if 1 < q < value and value % q == 0})


def run_external(tool, binary, name, value, workers):
    progress(f"{name}: {tool} on {len(str(value))} digits using {workers} workers")
    if tool == "ecm":
        with ThreadPoolExecutor(max_workers=workers) as pool:
            for bound in ECM_BOUNDS:
                progress(f"{name}: ECM B1={bound} ({workers} curves)")
                sigmas = [6 + randbelow(2**60) for _ in range(workers)]
                curves = pool.map(partial(ecm_curve, binary, value, bound), sigmas)
                divisors = proper_divisors(value, (q for curve in curves for q in curve))
                if divisors:
                    return divisors
        return []

    with TemporaryDirectory(prefix=f"solidus416-{tool}-") as workdir:
        if tool == "yafu":
            command = [binary, f"factor({value})", "-threads", str(workers)]
        else:
            command = [
                binary, str(value), f"tasks.threads={workers}", f"tasks.workdir={workdir}",
            ]
        output = Path(workdir) / "stdout"
        with output.open("w+", encoding="utf-8", errors="replace") as stream:
            result = subprocess.run(command, cwd=workdir, stdin=subprocess.DEVNULL, stdout=stream)
            stream.seek(0)
            if tool == "yafu":
                factors = [int(q) for line in stream for q in YAFU_FACTOR.findall(line)]
                log = Path(workdir) / "factor.log"
                if log.is_file():
                    with log.open(encoding="utf-8", errors="replace") as entries:
                        factors.extend(int(q) for line in entries for q in YAFU_FACTOR.findall(line))
            else:
                factors = list(number_lines(stream))
        if result.returncode:
            progress(f"{name}: {tool} exited with status {result.returncode}")
        return proper_divisors(value, factors)


def split_external(pari, value, name, tools, workers, mode, primes, composites):
    if pari.isprime(value):
        primes[value] += 1
        return
    for tool, binary in tools.items():
        if tool == "ecm" and mode != "ecm" and value < 10**94:
            continue
        try:
            divisors = run_external(tool, binary, name, value, workers)
        except (OSError, RuntimeError) as exc:
            progress(f"{name}: {exc}")
            continue
        if not divisors:
            progress(f"{name}: {tool} returned no usable divisor")
            continue
        remaining = value
        for q in divisors:
            while remaining % q == 0:
                split_external(pari, q, name, tools, workers, mode, primes, composites)
                remaining //= q
        if remaining > 1:
            split_external(pari, remaining, name, tools, workers, mode, primes, composites)
        return
    composites.append(value)


def factor_with_pari(job, *, stack_mb, datadir):
    name, composites = job
    pari = worker_pari(stack_mb, datadir)
    factors = Counter()
    for value in composites:
        progress(f"{name}: PARI factorint on {len(str(value))} digits")
        for q, exponent in factor_rows(pari.factorint(value)):
            factors[q] += exponent
    progress(f"{name}: PARI factorint finished")
    return name, factors


def complete_factorizations(pari, values, supplied, workers, stack_mb, datadir, mode):
    require(isinstance(supplied, dict) and supplied.keys() <= values.keys(),
            "supplied factors must be keyed by a factorization target")
    remainders = {
        name: checked_factors(pari, name, value, supplied.get(name, []), complete=False)
        for name, value in values.items()
    }
    tools = {name: str(Path(path).resolve()) for name, binary in BINARIES.items() if (path := which(binary))}
    if mode not in ("auto", "pari"):
        require(mode in tools, f"{BINARIES[mode]} is not on PATH")
        selected = (mode, "cado") if mode == "ecm" else (mode,)
        tools = {name: tools[name] for name in selected if name in tools}
    elif mode == "pari":
        tools = {}

    counts, jobs = {}, []
    for name, remaining in remainders.items():
        small, cofactor = trial_factorization(pari, remaining)
        primes = Counter(dict(small))
        primes.update(dict(supplied.get(name, [])))
        composites = []
        if cofactor != 1:
            split_external(pari, cofactor, name, tools, workers, mode, primes, composites)
        if composites:
            jobs.append((name, composites))
        counts[name] = primes

    if jobs:
        finish = partial(factor_with_pari, stack_mb=stack_mb, datadir=datadir)
        with mp.get_context("spawn").Pool(min(workers, len(jobs))) as pool:
            for name, factors in pool.imap_unordered(finish, jobs):
                counts[name].update(factors)

    results = {name: [[q, e] for q, e in sorted(primes.items())] for name, primes in counts.items()}
    for name, factors in results.items():
        checked_factors(pari, name, values[name], factors)
    return results


def legendre(value, p):
    return pow(value, (p - 1) // 2, p)


def twist_nonsquare(p):
    if p % 4 == 3:
        return p - 1
    return next(w for w in range(2, p) if legendre(w, p) == p - 1)


def field_sqrt(value, p, w):
    if value == 0:
        return 0
    if legendre(value, p) != 1:
        return None
    if p % 4 == 3:
        return pow(value, (p + 1) // 4, p)

    # Tonelli-Shanks with the same nonsquare used to define the twist.
    odd = p - 1
    power = (odd & -odd).bit_length() - 1
    odd >>= power
    c, t, root = pow(w, odd, p), pow(value, odd, p), pow(value, (odd + 1) // 2, p)
    while t != 1:
        i, square = 1, t * t % p
        while square != 1:
            i, square = i + 1, square * square % p
        b = pow(c, 1 << (power - i - 1), p)
        c = b * b % p
        root, t, power = root * b % p, t * c % p, i
    return root


@dataclass(frozen=True)
class Montgomery:
    p: int
    A: int
    B: int

    def rhs(self, u):
        return u * (u * (u + self.A) + 1) % self.p

    def on_curve(self, point):
        u, v = point
        return self.B * v * v % self.p == self.rhs(u)

    def point_at(self, u, w):
        p = self.p
        v = field_sqrt(self.rhs(u) * pow(self.B, -1, p) % p, p, w)
        return None if v is None else (u, min(v, p - v))

    def add(self, first, second):
        if first is None:
            return second
        if second is None:
            return first
        p, A, B = self.p, self.A, self.B
        u, v = first
        x, y = second
        if u != x:
            slope = (y - v) * pow(x - u, -1, p) % p
        elif (v + y) % p == 0:
            return None
        else:
            slope = (3 * u * u + 2 * A * u + 1) * pow(2 * B * v, -1, p) % p
        out_u = (B * slope * slope - A - u - x) % p
        return out_u, (slope * (u - out_u) - v) % p

    def mul(self, scalar, point):
        result = None
        for bit in range(scalar.bit_length() - 1, -1, -1):
            result = self.add(result, result)
            if (scalar >> bit) & 1:
                result = self.add(result, point)
        return result


def point_json(point):
    u, v = point
    return {"u": u, "v": v}


def read_point(model, data, name):
    require(isinstance(data, dict) and data.keys() == {"u", "v"}, f"{name}: expected u and v")
    point = data["u"], data["v"]
    require(all(type(x) is int and 0 <= x < model.p for x in point),
            f"{name}: noncanonical point coordinates")
    require(model.on_curve(point), f"{name}: point is off the Montgomery model")
    return point


def exact_order(model, point, order, prime_divisors):
    return (point is not None and model.mul(order, point) is None
            and all(model.mul(order // q, point) is not None for q in prime_divisors))


def find_prime_point(model, n, w, stop):
    for u in range(2, stop):
        point = model.point_at(u, w)
        if point is not None and model.mul(n, point) is None:
            return point
    return None


def cofactor_witness(model, n, cofactor, primes, w):
    for u in range(model.p):
        point = model.point_at(u, w)
        if point is None:
            continue
        point = model.mul(n, point)
        if exact_order(model, point, cofactor, primes):
            return point_json(point)
    raise ValueError(f"no point of exact order {cofactor} found")


def check_hasse(name, p, n, cofactor, order):
    require(n * n > 16 * p, f"{name}: subgroup prime does not exceed 4*sqrt(p)")
    require(order == cofactor * n, f"{name}: order does not equal cofactor times subgroup prime")
    require((order - p - 1)**2 <= 4 * p, f"{name}: order is outside the Hasse interval")


def validate_parameters(pari, doc, *, testing):
    require(isinstance(doc, dict), "expected a JSON object")
    for key in PARAMETERS[1:-1]:
        require(type(doc.get(key)) is int, f"{key}: expected an integer")
    p, k, a, d, n, n_twist = (doc[key] for key in ("p", "k", "a", "d", "n", "n_twist"))
    name = doc.get("curve")
    require(name in ("solidus416", "liquidus416"), "unsupported curve name")
    if name == "solidus416" and not testing:
        require(p == P416, "solidus416: incorrect field modulus")
    if name == "liquidus416" and not testing:
        require(p == LIQUIDUS_P, "liquidus416: field modulus does not match Solidus416 scalar order n")
    require(p > 3 and pari.isprime(p), "field_prime: p is not a prime greater than 3")
    require(n > 2 and pari.isprime(n), "n is not an odd prime")
    require(n_twist > 2 and pari.isprime(n_twist), "n_twist is not an odd prime")
    require(n != p and n_twist != p, "additive_transfer: a subgroup prime equals p")
    require(doc["byte_len"] == (p.bit_length() + 7) // 8, "incorrect byte_len")
    expected_a = -1 if name == "liquidus416" and (not testing or p % 4 == 1) else 1
    require(a == expected_a and 0 < k < p and d == -k, "invalid rigid Edwards parameters")
    require(legendre(a, p) == 1 and legendre(d, p) == p - 1, "completeness: invalid a or d")
    require(a != 1 or legendre(1 - d, p) == p - 1, "completeness: 1 - d is not a nonsquare")
    if a == 1:
        A, B, a24 = 4 * k + 2, 1, k
    else:
        inv = pow(a - d, -1, p)
        A, B = 2 * (a + d) * inv % p, 4 * inv % p
        a24 = (A - 2) * pow(4, -1, p) % p
    require((doc["A"], doc["B"], doc["a24"]) == (A, B, a24)
            and B % p and (A**2 - 4) % p and (4 * a24 - A + 2) % p == 0,
            "ladder: invalid Montgomery parameters")
    require(A % p and legendre(A**2 - 4, p) == p - 1
            and Montgomery(p, A, B).on_curve((0, 0)),
            "indistinguishability: Elligator 2 requires nonzero A and unique affine 2-torsion")

    order, twist_order = doc["curve_order"], doc["twist_order"]
    h, h_twist = doc["curve_cofactor"], doc["twist_cofactor"]
    expected_h, base_h_twist = (4, 4) if a == 1 else (
        8 if order % 8 == 0 else 4, 8 if twist_order % 8 == 0 else 4,
    )
    require(h == expected_h and (a != -1 or expected_h != base_h_twist), "invalid curve cofactor")
    min_twist_bits = doc["min_twist_bits"]
    require(0 <= min_twist_bits <= n_twist.bit_length(), "invalid minimum twist prime bit length")
    require(h_twist > 0 and h_twist % base_h_twist == 0, "invalid twist cofactor")
    odd = h_twist // base_h_twist
    require(odd == 1 or (odd % 2 and name != "liquidus416" and min_twist_bits > 0), "invalid odd twist cofactor")
    check_hasse("curve", p, n, h, order)
    check_hasse("twist", p, n_twist, h_twist, twist_order)
    require(order + twist_order == 2 * (p + 1), "curve and twist orders do not sum to 2(p + 1)")
    trace = p + 1 - order
    require(doc["trace"] == trace, "incorrect trace")
    values = factorization_values(p, trace, n, n_twist)
    if odd != 1:
        values["twist_odd_cofactor"] = odd
    return values


def models(doc):
    p, A, B = doc["p"], doc["A"], doc["B"]
    w = twist_nonsquare(p)
    return Montgomery(p, A, B), Montgomery(p, A, B * w % p), w


def check_basepoint(model, data, n, w, name):
    g = read_point(model, data, name)
    u, v = g
    require(u >= 2 and v == min(v, model.p - v), f"{name}: noncanonical basepoint")
    require(model.mul(n, g) is None, f"{name}: point does not have order {n}")
    require(find_prime_point(model, n, w, u) is None, f"{name}: u is not minimal")


def check_witnesses(doc, factors):
    curve, twist, w = models(doc)
    require(type(doc.get("twist_nonsquare")) is int and doc["twist_nonsquare"] == w,
            "incorrect canonical twist nonsquare")
    witnesses = doc["witnesses"]
    require(isinstance(witnesses, dict) and witnesses.keys() == {"Q", "G_twist", "Q_twist"},
            "expected Q, G_twist and Q_twist witnesses")
    check_basepoint(curve, doc["basepoint"], doc["n"], w, "basepoint (G)")
    check_basepoint(twist, witnesses["G_twist"], doc["n_twist"], w, "G_twist")
    twist_primes = [2] + [q for q, _ in factors.get("twist_odd_cofactor", [])]
    for name, model, h, primes in (
        ("Q", curve, doc["curve_cofactor"], [2]),
        ("Q_twist", twist, doc["twist_cofactor"], twist_primes),
    ):
        point = read_point(model, witnesses[name], name)
        require(exact_order(model, point, h, primes), f"{name}: point does not have exact order {h}")


def certify_metrics(doc, factors, min_discriminant, min_rho_bits):
    p, n, n_twist = doc["p"], doc["n"], doc["n_twist"]
    D = cm_discriminant(factors["disc"])
    degree = reduce_embedding_degree(p, n, n - 1, factors["n_minus_1"])
    twist_degree = reduce_embedding_degree(p, n_twist, n_twist - 1, factors["n_twist_minus_1"])
    rho = (log2(n) + log2(pi / 4)) / 2
    twist_rho = (log2(n_twist) + log2(pi / 4)) / 2
    metrics = {
        "cm_discriminant": D,
        "embedding_degree": degree,
        "twist_embedding_degree": twist_degree,
        "rho_bits": rho,
        "twist_rho_bits": twist_rho,
        "cube_root_bits": log2(n) / 3,
        "twist_cube_root_bits": log2(n_twist) / 3,
        "cm_discriminant_bits": log2(abs(D)),
    }
    criteria = {
        "field_prime": True,
        "curve_order_hasse_proven": True,
        "twist_order_hasse_proven": True,
        "rho": rho >= min_rho_bits,
        "twist_rho": twist_rho >= min_rho_bits,
        "additive_transfer": True,
        "multiplicative_transfer": MAX_EMBEDDING_INDEX * degree >= n - 1,
        "twist_multiplicative_transfer": MAX_EMBEDDING_INDEX * twist_degree >= n_twist - 1,
        "cm_discriminant": abs(D) > min_discriminant,
        "completeness": True,
        "ladder": True,
        "indistinguishability": True,
        "basepoint_minimal": True,
        "rigidity": True,
    }
    for name, passed in criteria.items():
        require(passed, f"SafeCurves criterion failed ({name})")
    return metrics, criteria


def rigidity_rule(doc, min_discriminant):
    if doc["a"] == 1:
        model = "a = 1, d = -k, Legendre(d) = Legendre(1 - d) = -1, A = 4*k + 2, B = 1"
        orders = "curve order = 4*n and twist order = 4*n_twist"
    else:
        model = "a = -1, d = -k, Legendre(d) = -1, A = 2*(a + d)/(a - d), B = 4/(a - d)"
        orders = "orders = h*n and h_twist*n_twist with {h, h_twist} = {4, 8}"
    if doc["curve"] != "liquidus416" and doc["min_twist_bits"]:
        orders = ("curve order = 4*n and n_twist is the largest prime divisor of twist order / 4 "
                  f"with bit length >= {doc['min_twist_bits']}")
    return (
        f"For fixed p, choose the least positive k with {model}, {orders}, "
        f"n and n_twist prime and different from p, |D| > {min_discriminant}, and "
        f"{MAX_EMBEDDING_INDEX}*ord_m(p) >= m - 1 for m in {{n, n_twist}}. "
        "On each model choose the least u >= 2 with a point of subgroup prime order, "
        "taking v = min(v, p - v). Use twist B' = B*w mod p with w = p - 1 for "
        "p = 3 mod 4 and otherwise the least nonsquare w >= 2."
    )


def certificate_primes(doc, factors):
    return {doc["p"], doc["n"], doc["n_twist"]} | {
        q for pairs in factors.values() for q, _ in pairs if q > 2**64
    }


def validate_ecpp(pari, q, encoded):
    require(isinstance(encoded, str), f"ECPP certificate for {q}: expected a PARI string")
    # Accept only integer or ECPP vector data before passing text to the GP parser.
    try:
        data = json.loads(encoded)
    except ValueError as exc:
        raise ValueError(f"ECPP certificate for {q}: invalid literal data") from exc
    if type(data) is int:
        require(q < 2**64 and data == q, f"ECPP certificate for {q}: incorrect value")
    else:
        require(isinstance(data, list) and data and all(
            isinstance(row, list) and len(row) == 5
            and all(type(x) is int for x in row[:4])
            and isinstance(row[4], list) and len(row[4]) == 2
            and all(type(x) is int for x in row[4])
            for row in data
        ), f"ECPP certificate for {q}: invalid ECPP vector")
        require(data[0][0] == q, f"ECPP certificate for {q}: incorrect value")
    require(pari.primecertisvalid(pari(encoded)) == 1, f"ECPP certificate for {q}: invalid proof")


def prove(pari, candidate, supplied, workers, stack_mb, datadir, mode, *,
          testing=False, min_discriminant=MIN_DISCRIMINANT, min_rho_bits=MIN_RHO_BITS):
    values = validate_parameters(pari, candidate, testing=testing)
    doc = {key: candidate[key] for key in PARAMETERS}
    curve, twist, w = models(doc)
    check_basepoint(curve, doc["basepoint"], doc["n"], w, "basepoint (G)")
    factors = complete_factorizations(pari, values, supplied, workers, stack_mb, datadir, mode)
    if "twist_odd_cofactor" in factors:
        require(all(q < doc["n_twist"] for q, _ in factors["twist_odd_cofactor"]),
                "n_twist is not the largest twist prime")
    metrics, criteria = certify_metrics(doc, factors, min_discriminant, min_rho_bits)
    for key in ("cm_discriminant", "embedding_degree", "twist_embedding_degree"):
        if candidate.get(key) is not None:
            require(candidate[key] == metrics[key], f"search result has incorrect {key}")

    n_twist = doc["n_twist"]
    g_twist = find_prime_point(twist, n_twist, w, twist.p)
    require(g_twist is not None, "no prime-order twist basepoint found")
    twist_primes = [2] + [q for q, _ in factors.get("twist_odd_cofactor", [])]
    doc["twist_nonsquare"] = w
    doc["witnesses"] = {
        "Q": cofactor_witness(curve, doc["n"], doc["curve_cofactor"], [2], w),
        "G_twist": point_json(g_twist),
        "Q_twist": cofactor_witness(twist, n_twist, doc["twist_cofactor"], twist_primes, w),
    }
    check_witnesses(doc, factors)

    ecpp = {}
    for q in sorted(certificate_primes(doc, factors)):
        encoded = str(pari.primecert(q))
        validate_ecpp(pari, q, encoded)
        ecpp[str(q)] = encoded
    return {
        **doc, **metrics,
        "factorization_status": "complete",
        "factorizations": factors,
        "ecpp_certificates": ecpp,
        "safecurves": criteria,
        "rigidity_rule": rigidity_rule(doc, min_discriminant),
    }


def verify(pari, doc, *, testing=False, min_discriminant=MIN_DISCRIMINANT, min_rho_bits=MIN_RHO_BITS):
    values = validate_parameters(pari, doc, testing=testing)
    require(doc.get("factorization_status") == "complete", "certificate factorization is incomplete")
    factors = doc["factorizations"]
    require(isinstance(factors, dict) and factors.keys() == values.keys(), "incorrect factorization targets")
    for name, value in values.items():
        checked_factors(pari, name, value, factors[name])
    if "twist_odd_cofactor" in factors:
        require(all(q < doc["n_twist"] for q, _ in factors["twist_odd_cofactor"]),
                "n_twist is not the largest twist prime")

    ecpp = doc["ecpp_certificates"]
    require(isinstance(ecpp, dict), "expected an object of ECPP certificates")
    expected = {str(q) for q in certificate_primes(doc, factors)}
    missing = expected - ecpp.keys()
    require(not missing, f"missing ECPP certificates for {', '.join(sorted(missing))}")
    require(ecpp.keys() == expected, "unexpected ECPP certificate keys")
    for key, encoded in ecpp.items():
        validate_ecpp(pari, int(key), encoded)

    check_witnesses(doc, factors)
    metrics, criteria = certify_metrics(doc, factors, min_discriminant, min_rho_bits)
    for key, value in metrics.items():
        actual = doc.get(key)
        if type(value) is int:
            require(type(actual) is int and actual == value, f"incorrect {key}")
        else:
            require(type(actual) is float and isclose(actual, value, rel_tol=0, abs_tol=1e-12),
                    f"incorrect {key}")
    reported = doc.get("safecurves")
    require(isinstance(reported, dict) and reported.keys() == criteria.keys()
            and all(passed is True for passed in reported.values()), "incorrect SafeCurves criteria")
    require(doc.get("rigidity_rule") == rigidity_rule(doc, min_discriminant), "incorrect rigidity rule")


def read_json(path):
    with path.open(encoding="utf-8") as stream:
        return json.load(stream)


def prove_file(pari, source, out, supplied, workers, stack_mb, datadir, mode, **thresholds):
    doc = prove(pari, read_json(source), supplied, workers, stack_mb, datadir, mode, **thresholds)
    write_json(out, json.dumps(doc, indent=2) + "\n")


def verify_file(pari, source, **thresholds):
    doc = read_json(source)
    verify(pari, doc, **thresholds)
    print(f"SafeCurves certificate verified for {doc['curve']} (k={doc['k']}).")


def self_test(pari, stack_mb, datadir):
    from copy import deepcopy
    from unittest.mock import patch

    thresholds = {"testing": True, "min_discriminant": 1_000, "min_rho_bits": 6.0}
    with TemporaryDirectory(prefix="solidus416-self-test-") as temp:
        source, cert = Path(temp) / "search.json", Path(temp) / "certificate.json"
        for name, p, k, a, bound in (("solidus416", 65_539, 148, 1, 11), ("liquidus416", 65_537, 75, -1, 10**7)):
            # Force the small solidus416 fixture through deferred search and the PARI cofactor worker.
            with patch("search_curve.TRIAL_FACTOR_LIMIT", bound):
                candidate = verify_candidate(pari, name, p, a, k, 1_000, 0, defer_factor=True)
                require(candidate is not None, f"missing self-test candidate {name}")
                write_json(source, json.dumps(candidate))
                supplied = {"disc": [[5, 1]]} if a == 1 else {}
                prove_file(pari, source, cert, supplied, 2, stack_mb, datadir, "pari", **thresholds)
            verify_file(pari, cert, **thresholds)
            original = read_json(cert)
            tampered = deepcopy(original)
            tampered["witnesses"]["Q"] = {"u": 0, "v": 0}
            cases = [(tampered, "Q: point does not have exact order")]
            tampered = deepcopy(original)
            tampered["witnesses"]["G_twist"]["v"] = p - original["witnesses"]["G_twist"]["v"]
            cases.append((tampered, "G_twist: noncanonical basepoint"))
            tampered = deepcopy(original)
            tampered["factorizations"]["disc"].pop()
            cases.append((tampered, "disc: factorization product"))
            tampered = deepcopy(original)
            tampered["ecpp_certificates"][str(p)] = str(original["n"])
            cases.append((tampered, "incorrect value"))
            tampered = {**original, "embedding_degree": original["embedding_degree"] + 1}
            cases.append((tampered, "incorrect embedding_degree"))
            for doc, reason in cases:
                write_json(cert, json.dumps(doc))
                try:
                    verify_file(pari, cert, **thresholds)
                except ValueError as exc:
                    require(reason in str(exc), f"unexpected tamper rejection: {exc}")
                else:
                    raise ValueError(f"self-test accepted tampering ({reason})")

    q = 18_446_744_073_709_551_629
    validate_ecpp(pari, q, str(pari.primecert(q)))
    print("SafeCurves self-test passed for both Edwards models and tamper checks.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_mutually_exclusive_group(required=True)
    commands.add_argument("--prove", type=Path, metavar="SEARCH_JSON")
    commands.add_argument("--verify", type=Path, metavar="CERT_JSON")
    commands.add_argument("--self-test", action="store_true")
    parser.add_argument("--out", type=Path, metavar="CERT_JSON")
    parser.add_argument("--workers", type=positive_int, default=os.cpu_count() or 1)
    parser.add_argument("--pari-datadir", type=Path)
    parser.add_argument("--stack-mb", type=positive_int, default=512)
    parser.add_argument("--factor-tool", choices=("auto", *BINARIES, "pari"), default="auto")
    parser.add_argument("--factors", type=Path, help="JSON object of target names to [prime, exponent] lists")
    args = parser.parse_args()
    if args.prove and not args.out:
        parser.error("--prove requires --out")
    if not args.prove and (args.out or args.factors):
        parser.error("--out and --factors apply only to --prove")
    if args.out and any(path and path.resolve() == args.out.resolve() for path in (args.prove, args.factors)):
        parser.error("input and output paths must be distinct")
    datadir = str(args.pari_datadir.resolve()) if args.pari_datadir else None

    try:
        pari = worker_pari(args.stack_mb, datadir)
        if args.self_test:
            self_test(pari, args.stack_mb, datadir)
        elif args.prove:
            supplied = read_json(args.factors) if args.factors else {}
            prove_file(pari, args.prove, args.out, supplied, args.workers, args.stack_mb, datadir, args.factor_tool)
            print(f"SafeCurves certificate written to {args.out}.")
        else:
            verify_file(pari, args.verify)
        return 0
    except (ImportError, KeyError, OSError, RuntimeError, TypeError, ValueError) as exc:
        print(f"SafeCurves certification failed: {exc}", file=sys.stderr)
        return 2
    except KeyboardInterrupt:
        print("SafeCurves certification interrupted.", file=sys.stderr)
        return 130


if __name__ == "__main__":
    sys.exit(main())

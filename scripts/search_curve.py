#!/usr/bin/env python3
"""Search for the first Edwards/Montgomery parameter in an inclusive k range."""

import argparse
from functools import cache, partial
import json
import multiprocessing as mp
import os
from pathlib import Path
import sys
from tempfile import NamedTemporaryFile
from time import monotonic


P416 = 2**416 - 2**208 - 1
MIN_DISCRIMINANT = 2**100
MAX_EMBEDDING_INDEX = 100
TRIAL_FACTOR_LIMIT = 10**7
PROGRESS_INTERVAL = 5.0


@cache
def worker_pari(stack_mb, datadir):
    # Every spawned worker initializes and caches its own PARI session.
    from cypari import pari

    stack_bytes = stack_mb * 1024**2
    init_bytes = min(16 * 1024**2, stack_bytes)
    pari.allocatemem(init_bytes, stack_bytes, silent=True)
    if datadir is not None:
        pari.default("datadir", datadir)
    pari.default("factor_proven", 1)
    return pari


def candidate_chunks(p, a, start, stop, chunk_size):
    exponent = (p - 1) // 2
    for first in range(start, stop + 1, chunk_size):
        last = min(first + chunk_size - 1, stop)
        candidates = [
            k for k in range(first, last + 1)
            if pow(-k, exponent, p) == p - 1
            and (a == -1 or pow(1 + k, exponent, p) == p - 1)
        ]
        yield last, candidates


def small_embedding_degree(p, n):
    residue = 1
    for degree in range(1, 10_001):
        residue = residue * p % n
        if residue == 1:
            return degree
    return None


def factor_rows(matrix):
    return [[int(q), int(e)] for q, e in zip(matrix[0], matrix[1], strict=True)]


def trial_factorization(pari, value):
    factors = factor_rows(pari.factor(value, TRIAL_FACTOR_LIMIT))
    cofactor = 1
    # PARI puts any unresolved composite in the last row.
    if factors and not pari.isprime(factors[-1][0]):
        q, exponent = factors.pop()
        cofactor = q**exponent
    return factors, cofactor


def reduce_embedding_degree(p, n, degree, factors):
    for q, exponent in factors:
        for _ in range(exponent):
            if pow(p, degree // q, n) != 1:
                break
            degree //= q
    return degree


def cm_discriminant(factors):
    squarefree = -1
    for q, exponent in factors:
        if exponent % 2:
            squarefree *= q
    return squarefree if squarefree % 4 == 1 else 4 * squarefree


def factorization_values(p, trace, n, n_twist):
    return {"disc": abs(trace**2 - 4 * p), "n_minus_1": n - 1, "n_twist_minus_1": n_twist - 1}


def basepoint(pari, curve, p, A, inv_B, n):
    infinity = pari([0])
    for u in range(2, p):
        rhs = u * (u * (u + A) + 1) * inv_B % p
        if not rhs or pow(rhs, (p - 1) // 2, p) != 1:
            continue
        v = int(pari.sqrt(pari.Mod(rhs, p)).lift())
        v = min(v, p - v)
        # This affine point has exact order n if n annihilates it, as n is prime.
        if pari.ellmul(curve, [u * inv_B % p, v * inv_B % p], n) == infinity:
            return {"u": u, "v": v}
    raise RuntimeError("no affine prime-order basepoint with u >= 2")


def largest_twist_prime(pari, m_twist, min_twist_bits, strict):
    if m_twist <= 2 or m_twist.bit_length() < min_twist_bits:
        return None, None
    if strict:
        return (m_twist, 1) if pari.isprime(m_twist) else (None, None)

    min_n_twist = max(3, 1 << (min_twist_bits - 1))
    max_cofactor = m_twist // min_n_twist
    # Trial division through this bound removes all other factors if a
    # qualifying prime exists. Use full factoring for large bounds.
    if max_cofactor < 1_000_000:
        factors = pari.factor(m_twist, max_cofactor + 1)
    else:
        factors = pari.factor(m_twist)
    primes = factors[0]
    n_twist = int(primes[len(primes) - 1])
    if n_twist < min_n_twist or not pari.isprime(n_twist):
        return None, None
    return n_twist, m_twist // n_twist


def verify_candidate(pari, curve_name, p, a, k, min_discriminant, min_twist_bits, *, defer_factor=False):
    if a == -1:
        # Direct search on E_{-1,-k}. Its birational Montgomery model is
        # B*v^2 = u^3 + A*u^2 + u, with A=2(a+d)/(a-d) and B=4/(a-d).
        # PARI uses x=u/B and y=v/B to retain the correct quadratic twist.
        inv_a_minus_d = pow(k - 1, -1, p)
        inv_four = pow(4, -1, p)
        A = -2 * (1 + k) * inv_a_minus_d % p
        B = 4 * inv_a_minus_d % p
        inv_B = (k - 1) * inv_four % p
        a24 = (A - 2) * inv_four % p
    else:
        # This Montgomery model is 4-isogenous to E_{1,-k}.
        A, B, inv_B, a24 = 4 * k + 2, 1, 1, k
    curve = pari.ellinit([0, A * inv_B % p, 0, inv_B**2 % p, 0], p)
    strict_twist = curve_name == "liquidus416" or min_twist_bits == 0
    # Negative torsion also screens the twist for small odd divisors.
    tors = (-8 if a == -1 else -4) if strict_twist else 4
    order = int(pari.ellsea(curve, tors))
    if order == 0:
        return None

    twist_order = 2 * (p + 1) - order
    curve_cofactor = 8 if a == -1 and order % 8 == 0 else 4
    twist_cofactor = 8 if a == -1 and twist_order % 8 == 0 else 4
    if order % curve_cofactor or twist_order % twist_cofactor:
        return None
    if a == -1 and curve_cofactor == twist_cofactor:
        return None
    n, m_twist = order // curve_cofactor, twist_order // twist_cofactor
    if n <= 2 or p == n or not pari.isprime(n):
        return None
    n_twist, twist_odd_cofactor = largest_twist_prime(
        pari, m_twist, min_twist_bits, strict_twist,
    )
    if n_twist is None or p == n_twist:
        return None

    if int(pari.ellsea(curve, 0)) != order:
        raise RuntimeError("filtered and full SEA point counts disagree")
    print(
        f"Candidate hit: curve={curve_name} k={k} "
        f"(n={n.bit_length()}b prime, n_twist={n_twist.bit_length()}b prime)",
        file=sys.stderr,
        flush=True,
    )

    for m in (n, n_twist):
        small_degree = small_embedding_degree(p, m)
        if small_degree is not None and MAX_EMBEDDING_INDEX * small_degree < m - 1:
            return None

    trace = p + 1 - order
    pending = {}
    for name, value in factorization_values(p, trace, n, n_twist).items():
        factors, cofactor = trial_factorization(pari, value)
        pending[name] = {"value": value, "small_factors": factors, "cofactor": cofactor}

    degrees = {}
    for name, m in (("n_minus_1", n), ("n_twist_minus_1", n_twist)):
        # Each stripped prime power is an exact contribution to the index.
        degrees[name] = reduce_embedding_degree(p, m, m - 1, pending[name]["small_factors"])
        if MAX_EMBEDDING_INDEX * degrees[name] < m - 1:
            return None

    deferred = defer_factor and any(entry["cofactor"] != 1 for entry in pending.values())
    discriminant = degree = twist_degree = None
    if not deferred:
        disc = pending["disc"]
        factors = disc["small_factors"]
        if disc["cofactor"] != 1:
            factors = factors + factor_rows(pari.factor(disc["cofactor"]))
        discriminant = cm_discriminant(factors)
        if abs(discriminant) <= min_discriminant:
            return None
        for name, m in (("n_minus_1", n), ("n_twist_minus_1", n_twist)):
            if pending[name]["cofactor"] != 1:
                factors = factor_rows(pari.factor(pending[name]["cofactor"]))
                degrees[name] = reduce_embedding_degree(p, m, degrees[name], factors)
            if MAX_EMBEDDING_INDEX * degrees[name] < m - 1:
                return None
        degree, twist_degree = degrees["n_minus_1"], degrees["n_twist_minus_1"]

    result = {
        "curve": curve_name,
        "byte_len": (p.bit_length() + 7) // 8,
        "p": p,
        "k": k,
        "a": a,
        "d": -k,
        "A": A,
        "B": B,
        "a24": a24,
        "curve_order": order,
        "curve_cofactor": curve_cofactor,
        "twist_order": twist_order,
        "n": n,
        "n_twist": n_twist,
        "twist_cofactor": twist_cofactor * twist_odd_cofactor,
        "min_twist_bits": min_twist_bits,
        "trace": trace,
        "cm_discriminant": discriminant,
        "embedding_degree": degree,
        "twist_embedding_degree": twist_degree,
        "basepoint": basepoint(pari, curve, p, A, inv_B, n),
        "factorization_status": "deferred" if deferred else "complete",
    }
    if deferred:
        result["pending_factorizations"] = pending
    return result


def search_chunk(chunk, *, curve_name, p, a, min_discriminant, min_twist_bits, stack_mb, datadir,
                 defer_factor):
    last, candidates = chunk
    if candidates:
        pari = worker_pari(stack_mb, datadir)
        for passed, k in enumerate(candidates, 1):
            try:
                result = verify_candidate(
                    pari, curve_name, p, a, k, min_discriminant, min_twist_bits,
                    defer_factor=defer_factor,
                )
            except RuntimeError as exc:
                raise RuntimeError(f"k={k}: {exc}") from exc
            if result is not None:
                return k, passed, result
    return last, len(candidates), None


def report_progress(start, checked_through, passed, started):
    elapsed = monotonic() - started
    rate = (checked_through - start + 1) / elapsed
    print(
        f"checked through k={checked_through}  Legendre-passed={passed}  "
        f"elapsed={elapsed:.1f}s  rate={rate:.1f} k/sec",
        file=sys.stderr,
        flush=True,
    )


def search(
    p, start, stop, chunk_size, workers, stack_mb, datadir, min_discriminant,
    min_twist_bits=0, *, curve_name="solidus416", defer_factor=False,
):
    a = -1 if curve_name == "liquidus416" and p % 4 == 1 else 1
    chunks = candidate_chunks(p, a, start, stop, chunk_size)
    check_chunk = partial(
        search_chunk, curve_name=curve_name, p=p, a=a, min_discriminant=min_discriminant,
        min_twist_bits=min_twist_bits, stack_mb=stack_mb, datadir=datadir,
        defer_factor=defer_factor,
    )
    workers = min(workers, (stop - start + chunk_size) // chunk_size)
    checked_through = start - 1
    passed = 0
    started = last_report = monotonic()
    with mp.get_context("spawn").Pool(workers) as pool:
        # imap retires chunks in input order, even when workers finish out of order.
        results = pool.imap(check_chunk, chunks)
        while True:
            try:
                checked_through, chunk_passed, result = results.next(PROGRESS_INTERVAL)
            except mp.TimeoutError:
                report_progress(start, checked_through, passed, started)
                last_report = monotonic()
                continue
            passed += chunk_passed
            if result is not None or checked_through == stop:
                report_progress(start, checked_through, passed, started)
                return result
            if monotonic() - last_report >= PROGRESS_INTERVAL:
                report_progress(start, checked_through, passed, started)
                last_report = monotonic()


def self_test(stack_mb, datadir):
    from unittest.mock import Mock, patch

    result = search(65_539, 1, 170, 24, 2, stack_mb, datadir, min_discriminant=1_000)
    expected = {
        "k": 148,
        "curve_order": 65_276,
        "twist_order": 65_804,
        "n": 16_319,
        "n_twist": 16_451,
        "cm_discriminant": -48_115,
        "embedding_degree": 16_318,
        "twist_embedding_degree": 235,
        "basepoint": {"u": 16, "v": 27_417},
        "factorization_status": "complete",
    }
    if result is None or any(result[key] != value for key, value in expected.items()):
        raise RuntimeError(f"self-test expected k=148 and its known parameters; got {result}")
    pari = worker_pari(stack_mb, datadir)
    args = (pari, "solidus416", 65_539, 1, 148, 1_000, 0)
    if verify_candidate(*args, defer_factor=True) != result:
        raise RuntimeError("defer mode did not complete the fully factored candidate")
    # The smaller bound leaves 41 * 199 unresolved on this fixture.
    bounded_pari = Mock(wraps=pari)
    with patch(f"{__name__}.TRIAL_FACTOR_LIMIT", 11):
        deferred = verify_candidate(bounded_pari, *args[1:], defer_factor=True)
        completed = verify_candidate(*args)
    if bounded_pari.coredisc.called or any(len(call.args) != 2 for call in bounded_pari.factor.call_args_list):
        raise RuntimeError("deferred search attempted full factorization")
    if completed != result or deferred is None or any(
        deferred[key] != value for key, value in {
            "factorization_status": "deferred",
            "basepoint": result["basepoint"],
            "cm_discriminant": None,
            "embedding_degree": None,
            "twist_embedding_degree": None,
        }.items()
    ) or deferred["pending_factorizations"]["n_minus_1"] != {
        "value": 16_318, "small_factors": [[2, 1]], "cofactor": 8_159,
    }:
        raise RuntimeError(f"self-test expected deferred factorization; got {deferred}")
    print("Self-test passed for complete and deferred modes (p=65539, k=148).")

    result = search(
        65_537, 1, 80, 16, 2, stack_mb, datadir, min_discriminant=1_000,
        curve_name="liquidus416",
    )
    expected = {
        "curve": "liquidus416",
        "byte_len": 3,
        "k": 75,
        "a": -1,
        "B": 38_968,
        "curve_order": 65_432,
        "curve_cofactor": 8,
        "twist_order": 65_644,
        "twist_cofactor": 4,
    }
    if result is None or any(result[key] != value for key, value in expected.items()):
        raise RuntimeError(f"self-test expected Liquidus416 k=75 and its known parameters; got {result}")

    # Here B is nonsquare. Counting the B=1 model would swap the two orders.
    result = verify_candidate(pari, "liquidus416", 65_537, -1, 251, 1_000, 0)
    expected = {
        "B": 28_312,
        "curve_order": 65_788,
        "curve_cofactor": 4,
        "twist_order": 65_288,
        "twist_cofactor": 8,
    }
    if result is None or any(result[key] != value for key, value in expected.items()):
        raise RuntimeError(f"self-test expected Liquidus416 k=251 and its known parameters; got {result}")
    if largest_twist_prime(pari, 17 * 65_537, 17, False) != (65_537, 17):
        raise RuntimeError("self-test failed for the relaxed twist bit-length boundary")
    print("Liquidus416 self-test passed for both cofactor orientations (p=65537).")


def write_json(path, document):
    path.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent, delete=False) as stream:
        temporary = Path(stream.name)
        try:
            stream.write(document)
            stream.close()
            os.chmod(temporary, 0o644)
            temporary.replace(path)
        finally:
            temporary.unlink(missing_ok=True)


def positive_int(value):
    number = int(value)
    if number < 1:
        raise argparse.ArgumentTypeError("must be a positive integer")
    return number


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--curve", choices=("solidus416", "liquidus416"), default="solidus416")
    parser.add_argument("--prime", type=positive_int, help="decimal scalar field prime for Liquidus416")
    parser.add_argument("--pari-datadir", type=Path, help="PARI data directory containing seadata")
    parser.add_argument("--workers", type=positive_int, default=os.cpu_count() or 1)
    parser.add_argument("--start-k", type=positive_int, default=1)
    parser.add_argument("--max-k", type=positive_int, default=200_000, help="inclusive upper bound")
    parser.add_argument("--chunk-size", type=positive_int, default=64)
    parser.add_argument("--out", type=Path, help="write the winning parameters as JSON")
    parser.add_argument("--defer-factor", action="store_true", help="defer unresolved composite cofactors")
    parser.add_argument("--stack-mb", type=positive_int, default=512, help="max PARI stack per worker in MiB")
    parser.add_argument(
        "--min-twist-bits", type=int, default=0,
        help="minimum twist prime bit length (default: strict cofactor, always strict for Liquidus416)",
    )
    parser.add_argument("--self-test", action="store_true", help="run a small-field search and exit")
    args = parser.parse_args()
    if args.max_k < args.start_k:
        parser.error("--max-k must be at least --start-k")
    if args.min_twist_bits < 0:
        parser.error("--min-twist-bits must be non-negative")
    if not args.self_test and (args.curve == "liquidus416") != (args.prime is not None):
        parser.error("--prime is required for --curve liquidus416 and applies only to liquidus416")
    datadir = str(args.pari_datadir.resolve()) if args.pari_datadir is not None else None

    try:
        if args.self_test:
            self_test(args.stack_mb, datadir)
            return 0
        if args.curve == "liquidus416":
            p, curve_name = args.prime, "liquidus416"
        else:
            p, curve_name = P416, "solidus416"
        if p <= 3 or not worker_pari(args.stack_mb, datadir).isprime(p):
            parser.error("the field modulus must be a proven prime greater than 3")
        result = search(
            p, args.start_k, args.max_k, args.chunk_size, args.workers,
            args.stack_mb, datadir, MIN_DISCRIMINANT, args.min_twist_bits,
            curve_name=curve_name, defer_factor=args.defer_factor,
        )
        if result is None:
            print(f"No qualifying curve for {args.start_k} <= k <= {args.max_k}.", file=sys.stderr)
            return 1
        document = json.dumps(result, indent=2) + "\n"
        if args.out is not None:
            write_json(args.out, document)
        print(document, end="")
        return 0
    except (RuntimeError, ImportError, OSError) as exc:
        print(f"Search failed: {exc}", file=sys.stderr)
        return 2
    except KeyboardInterrupt:
        print("Search interrupted.", file=sys.stderr)
        return 130


if __name__ == "__main__":
    sys.exit(main())

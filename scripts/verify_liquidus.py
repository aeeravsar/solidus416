#!/usr/bin/env python3
"""Verify Liquidus416 and emit deterministic reference vectors.

The Python arithmetic is variable-time and works with public test inputs.
"""

import argparse
import json
import sys
from dataclasses import dataclass
from functools import cached_property
from hashlib import shake_256
from pathlib import Path
from search_curve import positive_int, worker_pari, write_json
from verify_solidus import expand_message_xof, hash_vector_inputs

IDENTITY = (0, 1, 1, 0)
ELLIGATOR2_DST = b"Liquidus416/hash-to-curve"


def require(condition, message):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class Curve:
    p: int
    k: int
    n: int
    cofactor: int

    @property
    def byte_len(self):
        return (self.p.bit_length() + 7) // 8

    @property
    def enc_len(self):
        return self.p.bit_length() // 8 + 1

    @property
    def d(self):
        return -self.k % self.p

    @cached_property
    def A(self):
        return -2 * (1 + self.k) * pow(self.k - 1, -1, self.p) % self.p

    @cached_property
    def inv_B(self):
        return (self.k - 1) * pow(4, -1, self.p) % self.p

    @cached_property
    def B(self):
        return pow(self.inv_B, -1, self.p)

    @cached_property
    def a24(self):
        return (self.A - 2) * pow(4, -1, self.p) % self.p

    @cached_property
    def sqrt_parameters(self):
        odd, power = self.p - 1, 0
        while odd % 2 == 0:
            odd //= 2
            power += 1
        return odd, power, pow(self.d, odd, self.p)

    def sqrt(self, x):
        """Tonelli-Shanks using d as the field nonsquare."""
        p = self.p
        x %= p
        if x == 0:
            return 0
        if pow(x, (p - 1) // 2, p) != 1:
            return None
        odd, power, c = self.sqrt_parameters
        r, t = pow(x, (odd + 1) // 2, p), pow(x, odd, p)
        while t != 1:
            i, square = 1, t * t % p
            while square != 1:
                i += 1
                square = square * square % p
            b = pow(c, 1 << (power - i - 1), p)
            c, power = b * b % p, i
            r, t = r * b % p, t * c % p
        return r

    def ct_abs(self, x):
        x %= self.p
        return x + (x & 1) * (self.p - 2 * x)

    @cached_property
    def sqrt_m1(self):
        return self.ct_abs(pow(2, (self.p - 1) // 4, self.p))

    @cached_property
    def sqrt_2_div_i(self):
        root = self.sqrt(2 * pow(self.sqrt_m1, -1, self.p))
        require(root is not None, "2 / sqrt(-1) must be square")
        return self.ct_abs(root)

    def sqrt_ratio_i(self, u, v):
        """Return the square flag and the even root of u/v or sqrt(-1) * u/v.

        A zero denominator always returns (False, 0).
        """
        p = self.p
        require(p % 8 == 5, "sqrt_ratio_i requires p = 5 modulo 8")
        sqrt_m1 = self.sqrt_m1
        u, v = u % p, v % p
        v3 = v * v * v % p
        v7 = v3 * v3 * v % p
        r = u * v3 * pow(u * v7, (p - 5) // 8, p) % p
        check = v * r * r % p
        neg_u = -u % p
        correct = check == u
        flipped = check == neg_u
        flipped_i = check == neg_u * sqrt_m1 % p
        # RFC 9496 section 4.2. Use a fixed arithmetic schedule for root selection.
        r *= 1 + (flipped | flipped_i) * (sqrt_m1 - 1)
        return (v != 0) & (correct | flipped), self.ct_abs(r)

    def le(self, value):
        return value.to_bytes(self.byte_len, "little")

    def affine(self, point):
        x, y, z, _ = point
        inverse_z = pow(z, -1, self.p)
        return x * inverse_z % self.p, y * inverse_z % self.p

    def on_edwards(self, point):
        p = self.p
        x, y, z, t = point
        return (z % p != 0 and (x * y - z * t) % p == 0
                and (-x * x + y * y - z * z - self.d * t * t) % p == 0)

    def add(self, first, second):
        p = self.p
        x1, y1, z1, t1 = first
        x2, y2, z2, t2 = second
        a, b = (y1 - x1) * (y2 - x2) % p, (y1 + x1) * (y2 + x2) % p
        c, d = 2 * self.d * t1 * t2 % p, 2 * z1 * z2 % p
        e, f, g, h = b - a, d - c, d + c, b + a
        return e * f % p, g * h % p, f * g % p, e * h % p

    def double(self, point):
        p = self.p
        x, y, z, _ = point
        a, b, c = x * x % p, y * y % p, 2 * z * z % p
        e, g, h = (x + y)**2 - a - b, b - a, -a - b
        f = g - c
        return e * f % p, g * h % p, f * g % p, e * h % p

    def mul(self, scalar, point):
        require(scalar >= 0, "Edwards scalar must be nonnegative")
        result = IDENTITY
        for bit in range(scalar.bit_length() - 1, -1, -1):
            result = self.double(result)
            if (scalar >> bit) & 1:
                result = self.add(result, point)
        return result

    def montgomery_rhs(self, u):
        return u * (u * (u + self.A) + 1) % self.p

    def to_montgomery(self, point):
        p = self.p
        x, y = self.affine(point)
        if x == 0:
            return None if y == 1 else (0, 0)
        u = (1 + y) * pow(1 - y, -1, p) % p
        return u, u * pow(x, -1, p) % p

    def to_edwards(self, point):
        p = self.p
        if point is None:
            return IDENTITY
        u, v = point
        if (u, v) == (0, 0):
            return 0, p - 1, 1, 0
        x, y = u * pow(v, -1, p) % p, (u - 1) * pow(u + 1, -1, p) % p
        return x, y, 1, x * y % p

    def map_to_curve_elligator2(self, r):
        p = self.p
        denom = (1 + 2 * r * r) % p
        require(denom != 0, "Elligator 2 denominator is zero")
        u1 = -self.A * pow(denom, -1, p) % p
        is_sq1, v_raw = self.sqrt_ratio_i(self.montgomery_rhs(u1), self.B)
        if is_sq1:
            u, v = u1, self.ct_abs(v_raw)
        else:
            u = (-u1 - self.A) % p
            v = -self.ct_abs(v_raw * r * self.sqrt_2_div_i) % p
        require(self.B * v * v % p == self.montgomery_rhs(u), "Elligator 2 point is off the Montgomery curve")
        if (u, v) == (0, 0):
            return 0, p - 1, 1, 0
        x, y = u * (u + 1) % p, v * (u - 1) % p
        z, t = v * (u + 1) % p, u * (u - 1) % p
        require(z != 0, "Elligator 2 Edwards lift has zero Z")
        return x, y, z, t

    def from_uniform_bytes(self, data_2L):
        width = self.byte_len
        require(len(data_2L) == 2 * width, "wrong uniform input length")
        r0 = int.from_bytes(data_2L[:width], "little") % self.p
        r1 = int.from_bytes(data_2L[width:], "little") % self.p
        point = self.add(self.map_to_curve_elligator2(r0), self.map_to_curve_elligator2(r1))
        return self.mul(self.cofactor, point)

    def hash_to_curve(self, msg, dst=ELLIGATOR2_DST):
        return self.from_uniform_bytes(expand_message_xof(msg, dst, 2 * self.byte_len))

    def x_squared(self, y):
        p = self.p
        yy = y * y % p
        return (yy - 1) * pow(self.d * yy + 1, -1, p) % p

    def compress(self, point):
        x, y = self.affine(point)
        return (y | ((x & 1) << (8 * self.enc_len - 1))).to_bytes(self.enc_len, "little")

    def decompress(self, data):
        require(len(data) == self.enc_len, "wrong encoding length")
        sign, y = divmod(int.from_bytes(data, "little"), 1 << (8 * self.enc_len - 1))
        require(y < self.p, "noncanonical y")
        x = self.sqrt(self.x_squared(y))
        require(x is not None, "nonsquare radicand")
        require(x != 0 or sign == 0, "negative zero")
        if (x & 1) != sign:
            x = -x % self.p
        return x, y, 1, x * y % self.p


def json_int(document, key):
    value = document.get(key)
    require(type(value) is int, f"{key} must be a JSON integer")
    return value


def to_pari(curve, point):
    # (u/B, v/B) satisfies the monic Weierstrass equation used by PARI.
    return [0] if point is None else [coord * curve.inv_B % curve.p for coord in point]


def from_pari(curve, point):
    return None if len(point) == 1 else tuple(int(coord.lift()) * curve.B % curve.p for coord in point)


def verify_parameters(pari, document):
    require(isinstance(document, dict), "search result must be a JSON object")
    require(document.get("curve") == "liquidus416", "expected a liquidus416 search result")
    p, k, n, n_twist = (json_int(document, key) for key in ("p", "k", "n", "n_twist"))
    c, c_twist = (json_int(document, key) for key in ("curve_cofactor", "twist_cofactor"))
    require(p > 2 and p % 4 == 1 and pari.isprime(p), "p must be prime and 1 modulo 4")
    require((c, c_twist) in ((8, 4), (4, 8)), "incorrect curve and twist cofactor orientation")
    curve = Curve(p, k, n, c)
    require(k >= 1 and pow(curve.d, (p - 1) // 2, p) == p - 1, "k must be positive and d nonsquare")
    require(json_int(document, "d") in (-k, curve.d), "incorrect d")
    for key, expected in (("byte_len", curve.byte_len), ("a", -1), ("A", curve.A),
                          ("B", curve.B), ("a24", curve.a24)):
        require(json_int(document, key) == expected, f"incorrect {key}")
    if "enc_len" in document:
        require(json_int(document, "enc_len") == curve.enc_len, "incorrect enc_len")

    inv_B = curve.inv_B
    montgomery = pari.ellinit([0, curve.A * inv_B % p, 0, inv_B**2 % p, 0], p)
    order = int(pari.ellsea(montgomery, 0))
    twist_order = 2 * (p + 1) - order
    require(order == json_int(document, "curve_order") == c * n, "incorrect curve order")
    require(twist_order == json_int(document, "twist_order") == c_twist * n_twist, "incorrect twist order")
    for key, prime in (("n", n), ("n_twist", n_twist)):
        require(prime > 2 and prime != p and pari.isprime(prime), f"{key} must be an odd prime different from p")
    if "min_twist_bits" in document:
        require(0 <= json_int(document, "min_twist_bits") <= n_twist.bit_length(),
                "insufficient twist subgroup size")

    trace = p + 1 - order
    if "trace" in document:
        require(json_int(document, "trace") == trace, "incorrect Frobenius trace")
    supplied_factors = document.get("factorizations")
    if document.get("cm_discriminant") is not None:
        if isinstance(supplied_factors, dict) and "disc" in supplied_factors:
            disc_val = abs(trace**2 - 4 * p)
            rem, sqfree = disc_val, -1
            for q, exp in supplied_factors["disc"]:
                require(type(q) is int and type(exp) is int and q > 1 and exp > 0 and pari.isprime(q),
                        "invalid disc factor")
                rem, mod = divmod(rem, q**exp)
                require(mod == 0, "disc factorization does not divide |t^2 - 4p|")
                if exp % 2:
                    sqfree *= q
            require(rem == 1, "incomplete disc factorization")
            expected_disc = sqfree if sqfree % 4 == 1 else 4 * sqfree
        else:
            expected_disc = int(pari.coredisc(trace**2 - 4 * p))
        require(json_int(document, "cm_discriminant") == expected_disc,
                "incorrect CM discriminant")
    for key, factor_key, prime in (
        ("embedding_degree", "n_minus_1", n),
        ("twist_embedding_degree", "n_twist_minus_1", n_twist),
    ):
        if document.get(key) is not None:
            group_order = prime - 1
            if isinstance(supplied_factors, dict) and factor_key in supplied_factors:
                rem, degree = group_order, group_order
                for q, exp in supplied_factors[factor_key]:
                    require(type(q) is int and type(exp) is int and q > 1 and exp > 0 and pari.isprime(q),
                            f"invalid {factor_key} factor")
                    rem, mod = divmod(rem, q**exp)
                    require(mod == 0, f"{factor_key} factorization does not divide {prime - 1}")
                    for _ in range(exp):
                        if pow(p, degree // q, prime) != 1:
                            break
                        degree //= q
                require(rem == 1, f"incomplete {factor_key} factorization")
            else:
                degree = int(pari.znorder(pari.Mod(p, prime), [group_order, pari.factor(group_order)]))
            require(json_int(document, key) == degree, f"incorrect {key}")

    basepoint = document.get("basepoint")
    require(isinstance(basepoint, dict), "basepoint must be a JSON object")
    u, v = json_int(basepoint, "u"), json_int(basepoint, "v")
    require(2 <= u < p and 0 < v <= p // 2 and curve.B * v * v % p == curve.montgomery_rhs(u),
            "Montgomery generator is not a canonical point with u >= 2")
    generator_m = u, v
    infinity = pari([0])
    require(pari.ellmul(montgomery, to_pari(curve, generator_m), n) == infinity,
            "Montgomery generator is not in the prime-order subgroup")
    for candidate_u in range(2, u):
        candidate_v = curve.sqrt(curve.montgomery_rhs(candidate_u) * inv_B)
        if candidate_v not in (None, 0):
            require(pari.ellmul(montgomery, to_pari(curve, (candidate_u, candidate_v)), n) != infinity,
                    f"Montgomery generator u is not minimal (found {candidate_u})")
    generator_e = curve.to_edwards(generator_m)
    x, y = curve.affine(generator_e)
    params = {
        **document,
        "enc_len": curve.enc_len,
        "G_montgomery": {"u": u, "v": v},
        "G_edwards": {"x": x, "y": y},
        "G_edwards_compressed": curve.compress(generator_e).hex(),
    }
    return params, curve, montgomery, generator_m, generator_e


def affine_hex(curve, point):
    x, y = curve.affine(point)
    return {"x": curve.le(x).hex(), "y": curve.le(y).hex()}


def point_vector(curve, point, montgomery):
    require(curve.on_edwards(point), "point is off the extended Edwards curve")
    affine = curve.affine(point)
    require(curve.to_montgomery(point) == montgomery, "incorrect Edwards to Montgomery map")
    if montgomery is not None:
        u, v = montgomery
        require(curve.B * v * v % curve.p == curve.montgomery_rhs(u), "point is off the Montgomery curve")
        montgomery_hex = {"u": curve.le(u).hex(), "v": curve.le(v).hex()}
    else:
        montgomery_hex = None
    mapped = curve.to_edwards(montgomery)
    require(curve.on_edwards(mapped) and curve.affine(mapped) == affine, "birational map did not round trip")
    encoding = curve.compress(point)
    decoded = curve.decompress(encoding)
    require(curve.on_edwards(decoded) and curve.affine(decoded) == affine
            and curve.compress(decoded) == encoding, "compressed point did not round trip")
    return {"edwards": affine_hex(curve, point), "montgomery": montgomery_hex, "compressed": encoding.hex()}


def affine_add(curve, first, second):
    p = curve.p
    x1, y1 = curve.affine(first)
    x2, y2 = curve.affine(second)
    product = curve.d * x1 * x2 * y1 * y2 % p
    return ((x1 * y2 + y1 * x2) * pow(1 + product, -1, p) % p,
            (y1 * y2 + x1 * x2) * pow(1 - product, -1, p) % p)


def sample_points(pari, curve, montgomery):
    p = curve.p
    start = int.from_bytes(shake_256(b"Liquidus416 reference points").digest(curve.byte_len), "little") % p
    samples, torsion = [], None
    for offset in range(p):
        u = (start + offset) % p
        v = curve.sqrt(curve.montgomery_rhs(u) * curve.inv_B)
        if v in (None, 0):
            continue
        point = u, min(v, p - v)
        if len(samples) < 4:
            samples.append(point)
        if torsion is None:
            projected = pari.ellmul(montgomery, to_pari(curve, point), curve.n)
            half = pari.ellmul(montgomery, projected, curve.cofactor // 2)
            if from_pari(curve, half) == (0, 0):
                torsion = from_pari(curve, projected)
                if point not in samples:
                    samples.append(point)
        if len(samples) >= 4 and torsion is not None:
            return samples, torsion
    raise ValueError("could not find a point of exact cofactor order")


def rejected_encodings(curve):
    width = curve.enc_len
    sign_bit = 1 << (8 * width - 1)
    p = curve.p
    nonsquare_y = next(y for y in range(p) if pow(curve.x_squared(y), (p - 1) // 2, p) == p - 1)
    cases = (
        ("noncanonical y", curve.p.to_bytes(width, "little")),
        ("nonsquare radicand", nonsquare_y.to_bytes(width, "little")),
        ("negative zero", (sign_bit | 1).to_bytes(width, "little")),
        ("negative zero", (sign_bit | (curve.p - 1)).to_bytes(width, "little")),
        ("wrong encoding length", bytes(width - 1)),
        ("wrong encoding length", bytes(width + 1)),
    )
    for reason, data in cases:
        try:
            curve.decompress(data)
        except ValueError as exc:
            require(str(exc) == reason, f"incorrect rejection for {data.hex()}: {exc}")
        else:
            raise ValueError(f"accepted invalid encoding ({reason})")
    return [{"reason": reason, "input": data.hex()} for reason, data in cases]


def verify_group(pari, curve, montgomery, generator_m, generator_e):
    def multiply(scalar, point, point_m):
        result = curve.mul(scalar, point)
        expected = from_pari(curve, pari.ellmul(montgomery, to_pari(curve, point_m), scalar))
        return result, point_vector(curve, result, expected)

    n, c = curve.n, curve.cofactor
    multiples = []
    for scalar in (0, 1, 2, 3, 4, n - 1, n):
        _, vector = multiply(scalar, generator_e, generator_m)
        multiples.append({"scalar": curve.le(scalar).hex(), **vector})

    samples, full_torsion = sample_points(pari, curve, montgomery)
    points = [IDENTITY, generator_e, curve.mul(n - 1, generator_e)]
    torsion, clearing, maps = [], [], []
    for order in (2, 4, 8):
        if order > c:
            break
        point, vector = multiply(c // order, curve.to_edwards(full_torsion), full_torsion)
        require(curve.affine(curve.mul(order // 2, point)) == (0, curve.p - 1)
                and curve.affine(curve.mul(order, point)) == (0, 1), "incorrect torsion order")
        point_m = curve.to_montgomery(point)
        _, cleared = multiply(c, point, point_m)
        require(cleared["montgomery"] is None, "cofactor did not kill torsion")
        torsion.append({"order": order, "point": vector, "cleared": cleared})
        points.append(point)

    for point_m in samples:
        point = curve.to_edwards(point_m)
        vector = point_vector(curve, point, point_m)
        cleared, output = multiply(c, point, point_m)
        require(curve.affine(curve.mul(n, cleared)) == (0, 1), "cofactor clearing missed the prime subgroup")
        clearing.append({"input": vector, "output": output})
        maps.append(vector)
    require(any(entry["output"]["montgomery"] is not None for entry in clearing),
            "cofactor clearing samples all have trivial prime component")

    points.append(curve.add(generator_e, points[-1]))
    points_m = [curve.to_montgomery(point) for point in points]
    maps.extend(point_vector(curve, point, point_m) for point, point_m in zip(points, points_m))
    additions, doublings = [], []
    for i, (first, first_m) in enumerate(zip(points, points_m)):
        for j, (second, second_m) in enumerate(zip(points, points_m)):
            result = curve.add(first, second)
            expected = from_pari(curve, pari.elladd(montgomery, to_pari(curve, first_m), to_pari(curve, second_m)))
            require(curve.affine(result) == affine_add(curve, first, second), "affine Edwards addition disagrees")
            vector = point_vector(curve, result, expected)
            if i == j:
                doubled = curve.double(first)
                require(curve.on_edwards(doubled) and curve.affine(doubled) == curve.affine(result),
                        "Edwards doubling disagrees with addition")
                doublings.append({"input": affine_hex(curve, first), "output": vector})
            else:
                additions.append({"first": affine_hex(curve, first), "second": affine_hex(curve, second),
                                  "output": vector})
    return {"generator_multiples": multiples, "birational_map": maps, "edwards_add": additions,
            "edwards_double": doublings, "cofactor_clearing": clearing, "torsion": torsion}


def check_sqrt_ratio(curve, u, v):
    p = curve.p
    was_square, r = curve.sqrt_ratio_i(u, v)
    if v % p:
        ratio = u * pow(v, -1, p) % p
        expected = curve.sqrt(ratio)
        require(was_square == (expected is not None), "incorrect square-root ratio flag")
        if expected is None:
            expected = curve.sqrt(curve.sqrt_m1 * ratio)
        require(expected is not None and r % 2 == 0 and r in (expected, -expected % p),
                "incorrect square-root ratio root")
    else:
        require((was_square, r) == (False, 0), "incorrect square-root ratio with zero denominator")
    return was_square, r


def verify_hash_to_curve(pari, curve, montgomery):
    p, le, width = curve.p, curve.le, curve.byte_len
    require(curve.sqrt_m1 % 2 == curve.sqrt_2_div_i % 2 == 0
            and curve.sqrt_m1**2 % p == p - 1
            and curve.sqrt_m1 * curve.sqrt_2_div_i**2 % p == 2,
            "incorrect Elligator 2 square-root constants")
    sqrt_vectors = []
    for u, v in ((0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (1, 2), (4, 9), (p - 1, p - 2)):
        was_square, r = check_sqrt_ratio(curve, u, v)
        sqrt_vectors.append({"u": le(u).hex(), "v": le(v).hex(), "was_square": was_square, "r": le(r).hex()})

    def reference_map(r):
        u = -curve.A * pow(1 + 2 * r * r, -1, p) % p
        v = curve.sqrt(curve.montgomery_rhs(u) * curve.inv_B)
        is_square = v is not None
        if is_square:
            return is_square, (u, curve.ct_abs(v))
        u = (-u - curve.A) % p
        v = curve.sqrt(curve.montgomery_rhs(u) * curve.inv_B)
        require(v is not None, "Elligator 2 fallback has no square root")
        return is_square, (u, -curve.ct_abs(v) % p)

    mapping = []
    branches = {}
    for r in range(p):
        is_square, expected = reference_map(r)
        if r == 0 or is_square not in branches:
            if r != 0:
                branches[is_square] = r
            point = curve.map_to_curve_elligator2(r)
            mapping.append({"r": le(r).hex(), "square_branch": is_square,
                            **point_vector(curve, point, expected)})
        if len(branches) == 2:
            break
    require(len(branches) == 2, "Elligator 2 vectors did not cover both branches")

    def uniform_vector(data, point):
        r0 = int.from_bytes(data[:width], "little") % p
        r1 = int.from_bytes(data[width:], "little") % p
        left = to_pari(curve, reference_map(r0)[1])
        right = to_pari(curve, reference_map(r1)[1])
        total = pari.elladd(montgomery, left, right)
        expected = from_pari(curve, pari.ellmul(montgomery, total, curve.cofactor))
        require(curve.affine(curve.mul(curve.n, point)) == (0, 1), "hash output is outside the prime subgroup")
        return point_vector(curve, point, expected)

    uniform = []
    for data in (bytes(2 * width), le(branches[True]) + le(branches[False]), b"\xff" * (2 * width)):
        point = curve.from_uniform_bytes(data)
        uniform.append({"input": data.hex(), **uniform_vector(data, point)})

    hashes = []
    for msg, dst in hash_vector_inputs(ELLIGATOR2_DST):
        data = expand_message_xof(msg, dst, 2 * width)
        point = curve.hash_to_curve(msg, dst)
        if dst == ELLIGATOR2_DST:
            require(curve.affine(point) == curve.affine(curve.hash_to_curve(msg)), "incorrect default Elligator 2 DST")
        hashes.append({"message": msg.hex(), "dst": dst.hex(), "uniform_bytes": data.hex(),
                       **uniform_vector(data, point)})
    return sqrt_vectors, {"map_to_curve": mapping, "from_uniform_bytes": uniform, "messages": hashes}


def verify(pari, document):
    params, curve, montgomery, generator_m, generator_e = verify_parameters(pari, document)
    le = curve.le
    vectors = {
        "version": 1,
        "curve": "liquidus416",
        "byte_len": curve.byte_len,
        "enc_len": curve.enc_len,
        "encoding": "Little-endian field elements and scalars use byte_len bytes. Compressed Edwards "
                    "points use enc_len bytes with the parity of x in the high bit. Bytes are encoded "
                    "as hex. Montgomery infinity is null.",
        "constants": {
            "p": le(curve.p).hex(), "k": curve.k, "a": -1, "d": le(curve.d).hex(),
            "A": le(curve.A).hex(), "B": le(curve.B).hex(), "a24": le(curve.a24).hex(),
            "n": le(curve.n).hex(), "n_twist": le(params["n_twist"]).hex(),
            "curve_cofactor": curve.cofactor, "twist_cofactor": params["twist_cofactor"],
        },
        **verify_group(pari, curve, montgomery, generator_m, generator_e),
        "invalid_encodings": rejected_encodings(curve),
    }
    if curve.p % 8 == 5:
        constants = {"sqrt_m1": curve.sqrt_m1, "sqrt_2_div_i": curve.sqrt_2_div_i}
        params.update(constants)
        vectors["constants"].update({name: le(value).hex() for name, value in constants.items()})
        vectors["sqrt_ratio_i"], vectors["hash_to_curve"] = verify_hash_to_curve(pari, curve, montgomery)
    return params, vectors


def self_test(pari):
    # Known search results for both orientations. B for k=251 is nonsquare.
    fixtures = (
        {
            "k": 75, "d": -75, "A": 26_567, "B": 38_968, "a24": 55_794,
            "curve_order": 65_432, "curve_cofactor": 8, "n": 8_179,
            "twist_order": 65_644, "twist_cofactor": 4, "n_twist": 16_411,
            "trace": 106, "cm_discriminant": -62_728,
            "embedding_degree": 8_178, "twist_embedding_degree": 8_205,
            "basepoint": {"u": 4, "v": 14_425},
        },
        {
            "k": 251, "d": -251, "A": 37_223, "B": 28_312, "a24": 58_458,
            "curve_order": 65_788, "curve_cofactor": 4, "n": 16_447,
            "twist_order": 65_288, "twist_cofactor": 8, "n_twist": 8_161,
            "trace": -250, "cm_discriminant": -49_912,
            "embedding_degree": 5_482, "twist_embedding_degree": 1_360,
            "basepoint": {"u": 12, "v": 25_901},
        },
    )
    parameters, test_vectors = [], []
    expected = ((20_254, 13_108, "343300"), (21_052, 35_290, "da8900"))
    for fixture, (x, y, encoding) in zip(fixtures, expected, strict=True):
        document = {"curve": "liquidus416", "p": 65_537, "a": -1, "byte_len": 3, "min_twist_bits": 0, **fixture}
        params, vectors = verify(pari, document)
        require(params["G_edwards"] == {"x": x, "y": y} and params["G_edwards_compressed"] == encoding,
                f"generator differs from the known value for k={fixture['k']}")
        require(vectors["generator_multiples"][-2]["compressed"] == encoding[:-2] + "80"
                and vectors["generator_multiples"][-1]["compressed"] == "010000",
                "incorrect compressed inverse or identity")
        parameters.append(params)
        test_vectors.append(vectors)

    curve = Curve(137, 10, 19, 8)
    require(curve.byte_len == 1 and curve.enc_len == 2, "incorrect width for a byte-aligned prime")
    for point, encoding in (((0, 136, 1, 0), b"\x88\x00"), ((37, 0, 1, 0), b"\x00\x80")):
        require(curve.on_edwards(point) and curve.compress(point) == encoding and curve.decompress(encoding) == point,
                "incorrect encoding for a byte-aligned prime")
    document = {
        "curve": "liquidus416", "p": 101, "a": -1, "byte_len": 1,
        "k": 32, "d": -32, "A": 50, "B": 49, "a24": 12,
        "curve_order": 88, "curve_cofactor": 8, "n": 11,
        "twist_order": 116, "twist_cofactor": 4, "n_twist": 29,
        "basepoint": {"u": 16, "v": 24},
    }
    params, vectors = verify(pari, document)
    curve = Curve(document["p"], document["k"], document["n"], document["curve_cofactor"])
    for u in range(curve.p):
        for v in range(curve.p):
            check_sqrt_ratio(curve, u, v)
    return [*parameters, params], [*test_vectors, vectors]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--input", type=Path, help="certificate or search result JSON to verify")
    source.add_argument("--self-test", action="store_true", help="run verification self-tests")
    parser.add_argument("--out-vectors", type=Path, help="write deterministic test vectors as JSON")
    parser.add_argument("--pari-datadir", type=Path, help="PARI data directory containing seadata")
    parser.add_argument("--stack-mb", type=positive_int, default=512, help="maximum PARI stack in MiB")
    args = parser.parse_args()
    paths = [path.resolve() for path in (args.input, args.out_vectors) if path is not None]
    if len(paths) != len(set(paths)):
        parser.error("input and output paths must be distinct")

    try:
        datadir = str(args.pari_datadir.resolve()) if args.pari_datadir else None
        pari = worker_pari(args.stack_mb, datadir)
        if args.self_test:
            params, vectors = self_test(pari)
        else:
            with args.input.open(encoding="utf-8") as stream:
                params, vectors = verify(pari, json.load(stream))
        if args.out_vectors is not None:
            write_json(args.out_vectors, json.dumps(vectors, indent=2) + "\n")
        if args.self_test:
            print("Liquidus416 self-tests passed (p=65537 and p=101).")
        else:
            print(f"Liquidus416 verification passed (k={params['k']}).")
        return 0
    except (ImportError, OSError, RuntimeError, ValueError) as exc:
        print(f"Verification failed: {exc}", file=sys.stderr)
        return 2
    except KeyboardInterrupt:
        print("Verification interrupted.", file=sys.stderr)
        return 130


if __name__ == "__main__":
    sys.exit(main())

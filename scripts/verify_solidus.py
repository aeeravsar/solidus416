#!/usr/bin/env python3
"""Verify Solidus416 and emit deterministic reference vectors.

The Python arithmetic is variable-time and works with public test inputs.
"""

import argparse
import json
import sys
from dataclasses import dataclass
from functools import cached_property
from hashlib import shake_256
from pathlib import Path
from secrets import randbelow

from certify_safecurves import Montgomery, legendre
from search_curve import P416, positive_int, worker_pari, write_json

SELF_TEST_P = 65_519
DECAF_DST = b"Solidus416/hash-to-group"
OVERSIZE_DST_LEN = 64
TAG = b"Solidus416"
BATCH_WEIGHT_LIMIT = 2**128
IDENTITY = (0, 1, 1, 0)
TORSION_2 = (0, -1, 1, 0)
TORSION_4 = (1, 0, 1, 0)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def expand_message_xof(msg, dst, len_in_bytes):
    if len(dst) > 255:
        dst = shake_256(b"H2C-OVERSIZE-DST-" + dst).digest(OVERSIZE_DST_LEN)
    msg_prime = msg + len_in_bytes.to_bytes(2, "big") + dst + bytes([len(dst)])
    return shake_256(msg_prime).digest(len_in_bytes)


def hash_vector_inputs(default_dst):
    return (
        (b"", default_dst),
        (b"abc", default_dst),
        (b"abc", default_dst + b"custom"),
        (b"abc", bytes(range(256))),
    )


@dataclass(frozen=True)
class Curve:
    name: str
    p: int
    k: int
    n: int
    generator_m: tuple[int, int] | None = None

    @property
    def byte_len(self):
        return (self.p.bit_length() + 7) // 8

    @property
    def domain(self):
        return self.name.capitalize().encode("ascii")

    @property
    def d(self):
        return -self.k

    @property
    def A(self):
        return 4 * self.k + 2

    @cached_property
    def sqrt_minus_d(self):
        root = self.sqrt(self.k)
        require(root not in (None, 0), "k must be a nonzero square")
        return self.ct_abs(root)

    @cached_property
    def invsqrt_minus_d(self):
        return self.inverse(self.sqrt_minus_d)

    @cached_property
    def montgomery(self):
        return Montgomery(self.p, self.A, 1)

    @cached_property
    def Q_4(self):
        return self.p - 1, 2 * self.sqrt_minus_d % self.p

    def le(self, value):
        return value.to_bytes(self.byte_len, "little")

    def inverse(self, x):
        return pow(x, self.p - 2, self.p)

    def sqrt(self, x):
        r = pow(x, (self.p + 1) // 4, self.p)
        return r if (r * r - x) % self.p == 0 else None

    def ct_abs(self, x):
        x %= self.p
        return -x % self.p if x & 1 else x

    def sqrt_ratio_m1(self, u, v):
        """Return the square flag and the nonnegative root of u/v or -u/v.

        A zero denominator returns (False, 0), including when u is zero.
        """
        p = self.p
        if v % p == 0:
            return False, 0
        r = u * pow(u * v, (p - 3) // 4, p) % p
        return (r * r * v - u) % p == 0, self.ct_abs(r)

    def affine(self, point):
        x, y, z, _ = point
        inverse_z = pow(z, -1, self.p)
        return x * inverse_z % self.p, y * inverse_z % self.p

    def on_edwards(self, point):
        p = self.p
        x, y, z, t = point
        return (z % p != 0 and (x * y - z * t) % p == 0
                and (x * x + y * y - z * z - self.d * t * t) % p == 0)

    def add(self, first, second):
        p = self.p
        x1, y1, z1, t1 = first
        x2, y2, z2, t2 = second
        a, b = x1 * x2 % p, y1 * y2 % p
        c, d = self.d * t1 * t2 % p, z1 * z2 % p
        e = (x1 + y1) * (x2 + y2) - a - b
        f, g, h = d - c, d + c, b - a
        return e * f % p, g * h % p, f * g % p, e * h % p

    def mul(self, scalar, point):
        require(scalar >= 0, "Edwards scalar must be nonnegative")
        result = IDENTITY
        for bit in range(scalar.bit_length() - 1, -1, -1):
            result = self.add(result, result)
            if (scalar >> bit) & 1:
                result = self.add(result, point)
        return result

    def montgomery_rhs(self, u):
        return self.montgomery.rhs(u)

    def phi(self, point):
        p = self.p
        x, y, z, _ = point
        if x % p == 0:
            return None
        x_inv = pow(x, -1, p)
        ratio = y * x_inv % p
        return ratio**2 % p, ratio * (2 * z * z - x * x - y * y) * x_inv**2 % p

    def edwards_generator(self, generator):
        p = self.p
        u, v = generator
        root = self.sqrt(u)
        require(root not in (None, 0), "Montgomery generator u has no nonzero square root")
        lifts = []
        for r in (root, -root % p):
            denominator = (1 + u + v * pow(r, -1, p)) % p
            if not denominator:
                continue
            x_root = self.sqrt(2 * pow(denominator, -1, p))
            if x_root in (None, 0):
                continue
            for x in (x_root, -x_root % p):
                y = r * x % p
                point = (x, y, 1, x * y % p)
                if self.on_edwards(point) and self.phi(point) == generator:
                    lifts.append(point)
        require(len(lifts) == 2, "Montgomery generator does not have two Edwards lifts")
        generators = [point for point in lifts if self.affine(self.mul(self.n, point)) == (0, 1)]
        require(len(generators) == 1, "Montgomery generator has no unique prime-order Edwards lift")
        require(self.affine(self.add(generators[0], TORSION_2)) in map(self.affine, lifts),
                "Edwards generator lifts do not differ by the isogeny kernel")
        return generators[0]

    def ladder(self, scalar, u):
        """Raw scalar multiplication with a24 = (A - 2) / 4."""
        p = self.p
        bits = p.bit_length()
        require(0 <= scalar < 2**bits, "Montgomery scalar is outside the ladder bit width")
        x2, z2, x3, z3, swap = 1, 0, u, 1, 0
        for bit in range(bits - 1, -1, -1):
            next_swap = (scalar >> bit) & 1
            if swap ^ next_swap:
                x2, x3 = x3, x2
                z2, z3 = z3, z2
            swap = next_swap
            a, b = x2 + z2, x2 - z2
            aa, bb = a * a % p, b * b % p
            e = aa - bb
            da, cb = (x3 - z3) * a % p, (x3 + z3) * b % p
            x3, z3 = (da + cb)**2 % p, u * (da - cb)**2 % p
            x2, z2 = aa * bb % p, e * (aa + self.k * e) % p
        if swap:
            x2, z2 = x3, z3
        return x2 * self.inverse(z2) % p

    def clamp_x416(self, secret_bytes):
        require(len(secret_bytes) == self.byte_len, "wrong X416 secret length")
        k = bytearray(secret_bytes)
        k[0] &= 0xFC
        k[-1] |= 0x80
        return int.from_bytes(k, "little")

    def x416(self, secret_bytes, u):
        return self.ladder(self.clamp_x416(secret_bytes), u)

    def x416_base(self, secret_bytes):
        return self.x416(secret_bytes, self.generator_m[0])

    def decaf_decompress(self, data):
        require(len(data) == self.byte_len, "wrong Decaf encoding length")
        p = self.p
        s = int.from_bytes(data, "little")
        require(s < p, "noncanonical Decaf encoding")
        require(s % 2 == 0, "negative Decaf encoding")
        ss = s * s % p
        u1 = (1 + ss) % p
        u2 = (u1 * u1 + 4 * self.k * ss) % p
        was_sq, invsqrt = self.sqrt_ratio_m1(1, u2 * u1 * u1)
        require(was_sq, "Decaf encoding has a nonsquare radicand")
        u3 = self.ct_abs(2 * s * invsqrt * u1 * self.sqrt_minus_d)
        x = u3 * invsqrt * u2 * self.invsqrt_minus_d % p
        y = (1 - ss) * invsqrt * u1 % p
        return x, y, 1, x * y % p

    def decaf_compress(self, point):
        p = self.p
        x, _, z, t = point
        one_minus_d = 1 + self.k
        u1 = (x + t) * (x - t) % p
        _, invsqrt = self.sqrt_ratio_m1(1, u1 * x * x * one_minus_d)
        ratio = self.ct_abs(invsqrt * u1 * self.sqrt_minus_d)
        u2 = (self.invsqrt_minus_d * ratio * z - t) % p
        s = self.ct_abs(invsqrt * x * u2 * one_minus_d)
        return self.le(s)

    def decaf_equals(self, first, second):
        return (first[0] * second[1] - first[1] * second[0]) % self.p == 0

    def decaf_to_montgomery(self, point):
        x, y, _, _ = point
        return (y * self.inverse(x))**2 % self.p

    def decaf_map(self, data):
        require(len(data) == self.byte_len, "wrong Decaf map input length")
        p = self.p
        t = int.from_bytes(data, "little") % p
        r = -t * t % p
        r_plus_one, r_minus_one = r + 1, r - 1
        one_minus_two_d = 1 + 2 * self.k
        u0 = -r_minus_one * self.k % p
        u1 = (u0 + 1) * (u0 - r) % p
        was_sq, v = self.sqrt_ratio_m1(one_minus_two_d, r_plus_one * u1)
        v_prime, sgn = (v, 1) if was_sq else (t * v % p, -1)
        s = v_prime * r_plus_one % p
        ss = s * s % p
        w0, w1, w2 = 2 * self.ct_abs(s), ss + 1, ss - 1
        w3 = (v_prime * s * r_minus_one * one_minus_two_d + sgn) % p
        return w0 * w3 % p, w2 * w1 % p, w1 * w3 % p, w0 * w2 % p

    def decaf_from_uniform_bytes(self, data):
        width = self.byte_len
        require(len(data) == 2 * width, "wrong uniform input length")
        return self.add(self.decaf_map(data[:width]), self.decaf_map(data[width:]))

    def decaf_hash_to_group(self, msg, dst=DECAF_DST):
        return self.decaf_from_uniform_bytes(expand_message_xof(msg, dst, 2 * self.byte_len))

    def ell2_decode(self, r):
        p = self.p
        denom = (1 - r * r) % p
        if denom == 0:
            return 0
        u1 = -self.A * self.inverse(denom) % p
        return u1 if self.sqrt(self.montgomery_rhs(u1)) is not None else (-u1 - self.A) % p

    def ell2_encode(self, u, v_is_neg):
        """Invert Elligator 2 for the u-coordinate of a Montgomery point."""
        u %= self.p
        u_plus_a = (u + self.A) % self.p
        if not u or not u_plus_a:
            return None
        num, den = (u, u_plus_a) if v_is_neg else (u_plus_a, u)
        ok, r = self.sqrt_ratio_m1(num, den)
        return self.ct_abs(r) if ok else None

    def ell2_encode_stealth(self, secret_bytes, tweak_byte):
        require(0 <= tweak_byte <= 255, "Elligator 2 tweak must be a byte")
        point = self.montgomery.mul(self.clamp_x416(secret_bytes), self.generator_m)
        coset, sign_bit, neg_p = tweak_byte & 3, (tweak_byte >> 2) & 1, (tweak_byte >> 3) & 1
        if neg_p and point is not None:
            point = (point[0], -point[1] % self.p)
        shifted = self.montgomery.add(point, self.montgomery.mul(coset, self.Q_4))
        if shifted is None:
            return None
        u, v = shifted
        r_abs = self.ell2_encode(u, bool(v & 1))
        if r_abs is None:
            return None
        return self.le(-r_abs % self.p if sign_bit else r_abs)


def derive_key(curve, generator, seed):
    require(len(seed) == curve.byte_len, "wrong Schnorr seed length")
    scalar_bytes, prefix_bytes = 2 * curve.byte_len, curve.byte_len
    material = expand_message_xof(seed, TAG + b"/key", scalar_bytes + prefix_bytes)
    scalar = int.from_bytes(material[:scalar_bytes], "little") % curve.n
    require(scalar != 0, "Schnorr seed derives a zero secret scalar")
    key = curve.decaf_compress(curve.mul(scalar, generator))
    return scalar, material[scalar_bytes:], key


def schnorr_payload(context, message):
    require(isinstance(context, bytes) and len(context) <= 255, "invalid Schnorr context")
    return bytes([len(context)]) + context + message


def hash_scalar(curve, purpose, transcript):
    digest = expand_message_xof(transcript, TAG + b"/" + purpose, 2 * curve.byte_len)
    return int.from_bytes(digest, "little") % curve.n


def schnorr_sign(curve, generator, seed, message, context=b""):
    return _schnorr_sign(curve, generator, seed, message, context, b"nonce", b"")


def schnorr_sign_hedged(curve, generator, seed, message, aux_rand, context=b""):
    require(len(aux_rand) == curve.byte_len, "wrong Schnorr auxiliary randomness length")
    return _schnorr_sign(curve, generator, seed, message, context, b"hedged-nonce", aux_rand)


def _schnorr_sign(curve, generator, seed, message, context, nonce_tag, aux_rand):
    scalar, prefix, key = derive_key(curve, generator, seed)
    payload = schnorr_payload(context, message)
    nonce = hash_scalar(curve, nonce_tag, prefix + aux_rand + key + payload)
    require(nonce != 0, "Schnorr nonce is zero")
    commitment = curve.decaf_compress(curve.mul(nonce, generator))
    c = hash_scalar(curve, b"challenge", commitment + key + payload)
    return key, commitment + curve.le((nonce + c * scalar) % curve.n)


@dataclass(frozen=True)
class VerifyingKey:
    point: tuple

    @classmethod
    def decode(cls, curve, key):
        point = curve.decaf_decompress(key)
        require(not curve.decaf_equals(point, IDENTITY), "identity Schnorr public key")
        return cls(point)


def schnorr_terms(curve, key, message, signature, context):
    width = curve.byte_len
    require(len(signature) == 2 * width, "wrong Schnorr signature length")
    commitment = signature[:width]
    s = int.from_bytes(signature[width:], "little")
    require(s < curve.n, "noncanonical Schnorr scalar")
    return s, *schnorr_point_terms(curve, key, message, commitment, context)


def schnorr_point_terms(curve, key, message, commitment, context):
    a = VerifyingKey.decode(curve, key).point
    r = curve.decaf_decompress(commitment)
    c = hash_scalar(curve, b"challenge", commitment + key + schnorr_payload(context, message))
    return c, r, a


def schnorr_verify(curve, generator, key, message, signature, context=b""):
    """Check the verification equation for a canonical nonidentity public key."""
    try:
        s, c, r, a = schnorr_terms(curve, key, message, signature, context)
    except ValueError:
        return False
    return curve.decaf_equals(curve.mul(s, generator), curve.add(r, curve.mul(c, a)))


def schnorr_batch_equation(curve, generator, terms, weights):
    """Evaluate one weighted Schnorr equation with the supplied vector weights."""
    limit = min(curve.n, BATCH_WEIGHT_LIMIT)
    require(terms and len(terms) == len(weights), "invalid Schnorr batch size")
    require(all(1 <= z < limit for z in weights), "invalid Schnorr batch weight")
    lhs = 0
    rhs = IDENTITY
    for (s, c, r, a), z in zip(terms, weights, strict=True):
        lhs = (lhs + z * s) % curve.n
        rhs = curve.add(rhs, curve.add(curve.mul(z, r), curve.mul(z * c % curve.n, a)))
    return curve.decaf_equals(curve.mul(lhs, generator), rhs)


def schnorr_verify_batch(curve, generator, entries):
    """Check a nonempty batch with fresh, independent 128-bit weights."""
    try:
        terms = [schnorr_terms(curve, *entry) for entry in entries]
        limit = min(curve.n, BATCH_WEIGHT_LIMIT)
        weights = [randbelow(limit - 1) + 1 for _ in terms]
        return schnorr_batch_equation(curve, generator, terms, weights)
    except ValueError:
        return False


def half_agg_weights(curve, entries, commitments):
    require(entries and len(entries) == len(commitments), "invalid half-aggregate size")
    transcript_input = len(entries).to_bytes(8, "little")
    for (key, message, context), commitment in zip(entries, commitments, strict=True):
        require(len(key) == len(commitment) == curve.byte_len, "invalid half-aggregate encoding length")
        require(len(context) <= 255, "invalid half-aggregate context")
        transcript_input += (key + commitment + bytes([len(context)]) + context
                             + len(message).to_bytes(8, "little") + message)
    transcript = expand_message_xof(transcript_input, TAG + b"/half-agg-transcript", 64)
    return [hash_scalar(curve, b"half-agg-weight", transcript + i.to_bytes(8, "little"))
            for i in range(len(entries))]


def half_aggregate(curve, signed_entries):
    width = curve.byte_len
    entries, commitments, responses = [], [], []
    for key, message, signature, context in signed_entries:
        require(len(signature) == 2 * width, "wrong Schnorr signature length")
        s = int.from_bytes(signature[width:], "little")
        require(s < curve.n, "noncanonical Schnorr scalar")
        entries.append((key, message, context))
        commitments.append(signature[:width])
        responses.append(s)
    weights = half_agg_weights(curve, entries, commitments)
    return commitments, curve.le(sum(z * s for z, s in zip(weights, responses, strict=True)) % curve.n)


def verify_half_aggregate(curve, generator, entries, commitments, response):
    try:
        s = int.from_bytes(response, "little")
        require(len(response) == curve.byte_len and s < curve.n, "noncanonical half-aggregate scalar")
        weights = half_agg_weights(curve, entries, commitments)
        rhs = IDENTITY
        for (key, message, context), commitment, z in zip(entries, commitments, weights, strict=True):
            c, r, a = schnorr_point_terms(curve, key, message, commitment, context)
            rhs = curve.add(rhs, curve.add(curve.mul(z, r), curve.mul(z * c % curve.n, a)))
        return curve.decaf_equals(curve.mul(s, generator), rhs)
    except ValueError:
        return False


def json_int(document, key):
    value = document.get(key)
    require(type(value) is int, f"{key} must be a JSON integer")
    return value


def verify_field(pari, p):
    require(p % 4 == 3 and pari.isprime(p), "p must be prime and 3 modulo 4")
    if p == P416:
        require(p % 8 == 7, "Solidus416 p must be 7 modulo 8")
        require(all(not pari.isprime(2**(2 * m) - 2**m - 1)
                    for m in range(190, 224) if m != 208),
                "Solidus416 is not unique among the Goldilocks candidates for 190 <= m <= 223")


def verify_parameters(pari, document, *, self_test=False):
    require(isinstance(document, dict), "search result must be a JSON object")
    name = document.get("curve")
    if self_test:
        require(name == "self-test", "unexpected self-test curve name")
        expected_p, min_discriminant = SELF_TEST_P, 1000
    else:
        require(name == "solidus416", "expected a Solidus416 input")
        expected_p, min_discriminant = P416, 2**100
    p, k, n = (json_int(document, key) for key in ("p", "k", "n"))
    require(p == expected_p, "unexpected base field prime")
    verify_field(pari, p)
    require(k >= 1, "k must be positive")
    basepoint = document.get("basepoint")
    require(isinstance(basepoint, dict), "basepoint must be a JSON object")
    generator_m = tuple(json_int(basepoint, coord) for coord in ("u", "v"))
    curve = Curve(name, p, k, n, generator_m)
    for label, expected in (("byte_len", curve.byte_len), ("d", curve.d), ("A", curve.A), ("a24", k)):
        require(json_int(document, label) == expected, f"incorrect {label}")
    for label, expected in (("a", 1), ("B", 1), ("curve_cofactor", 4)):
        if label in document:
            require(json_int(document, label) == expected, f"incorrect {label}")
    for value in (curve.d, 1 - curve.d):
        require(pow(value, (p - 1) // 2, p) == p - 1, "d and 1 - d must be nonsquares")

    montgomery = pari.ellinit([0, curve.A, 0, 1, 0], p)
    order = int(pari.ellsea(montgomery, 0))
    require(order == json_int(document, "curve_order") == 4 * n, "incorrect curve order")
    twist_order = 2 * (p + 1) - order
    n_twist = json_int(document, "n_twist")
    require(twist_order == json_int(document, "twist_order"), "incorrect twist order")
    for label, prime in (("n", n), ("n_twist", n_twist)):
        require(prime > 2 and prime != p and pari.isprime(prime),
                f"{label} must be an odd prime different from p")
    require(twist_order % (4 * n_twist) == 0, "4*n_twist must divide the twist order")
    twist_cofactor = json_int(document, "twist_cofactor")
    require(twist_order // n_twist == twist_cofactor, "incorrect twist cofactor")
    if "min_twist_bits" in document:
        min_twist_bits = json_int(document, "min_twist_bits")
        require(0 <= min_twist_bits <= n_twist.bit_length(), "insufficient twist subgroup size")
        if min_twist_bits == 0:
            require(twist_cofactor == 4, "strict twist must have cofactor four")
    if twist_cofactor > n_twist:
        require(int(list(pari.factor(twist_cofactor)[0])[-1]) <= n_twist,
                "n_twist is not the largest prime factor of the twist order")
    trace = p + 1 - order
    require(trace == json_int(document, "trace"), "incorrect Frobenius trace")
    supplied_factors = document.get("factorizations")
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
        disc = sqfree if sqfree % 4 == 1 else 4 * sqfree
    else:
        disc = int(pari.coredisc(trace**2 - 4 * p))
    require(disc == json_int(document, "cm_discriminant") and abs(disc) > min_discriminant,
            "incorrect or insufficient CM discriminant")

    security = {
        "field_bits": p.bit_length(),
        "subgroup_bits": n.bit_length(),
        "twist_subgroup_bits": n_twist.bit_length(),
        "cm_discriminant_bits": abs(disc).bit_length(),
    }
    for prefix, factor_key, prime in (("", "n_minus_1", n), ("twist_", "n_twist_minus_1", n_twist)):
        group_order = prime - 1
        if isinstance(supplied_factors, dict) and factor_key in supplied_factors:
            rem, degree = group_order, group_order
            for q, exp in supplied_factors[factor_key]:
                require(type(q) is int and type(exp) is int and q > 1 and exp > 0 and pari.isprime(q),
                        f"invalid {factor_key} factor")
                rem, mod = divmod(rem, q**exp)
                require(mod == 0, f"{factor_key} factorization does not divide {group_order}")
                for _ in range(exp):
                    if pow(p, degree // q, prime) != 1:
                        break
                    degree //= q
            require(rem == 1, f"incomplete {factor_key} factorization")
        else:
            degree = int(pari.znorder(pari.Mod(p, prime), [group_order, pari.factor(group_order)]))
        label = prefix + "embedding_degree"
        require(degree == json_int(document, label) and 100 * degree >= group_order,
                f"incorrect or insufficient {label}")
        security[prefix + "embedding_index"] = group_order // degree

    u, v = generator_m
    require(2 <= u < p and 0 < v <= p // 2 and v * v % p == curve.montgomery_rhs(u),
            "Montgomery generator is not a canonical point with u >= 2")
    infinity = pari([0])
    require(pari.ellmul(montgomery, generator_m, n) == infinity,
            "Montgomery generator is not in the prime-order subgroup")
    for candidate_u in range(2, u):
        candidate_v = curve.sqrt(curve.montgomery_rhs(candidate_u))
        if candidate_v is not None:
            require(pari.ellmul(montgomery, (candidate_u, candidate_v), n) != infinity,
                    f"Montgomery generator u is not minimal (found {candidate_u})")

    generator_e = curve.edwards_generator(generator_m)
    q4 = curve.Q_4
    require(curve.montgomery.on_curve(q4) and legendre(q4[0], p) == p - 1
            and pari_point(pari.ellmul(montgomery, q4, 2)) == curve.montgomery.mul(2, q4) == (0, 0)
            and curve.montgomery.mul(4, q4) is None
            and pari_point(pari.ellmul(montgomery, q4, 4)) is None,
            "incorrect Montgomery order-four point")
    x, y = curve.affine(generator_e)
    params = {
        **document,
        "curve_cofactor": 4,
        "Q_4": dict(zip(("u", "v"), q4, strict=True)),
        "G_E": {"x": x, "y": y},
        "G_Decaf": curve.decaf_compress(generator_e).hex(),
        "decaf_constants": {
            "minus_d": k,
            "one_minus_d": 1 + k,
            "one_minus_two_d": 1 + 2 * k,
            "sqrt_minus_d": curve.sqrt_minus_d,
            "invsqrt_minus_d": curve.invsqrt_minus_d,
        },
        "security": security,
    }
    return params, curve, montgomery, generator_m, generator_e


def pari_point(point):
    if len(point) == 1:
        return None
    return tuple(int(coord.lift()) for coord in point)


def affine_hex(curve, point):
    x, y = curve.affine(point)
    return {"x": curve.le(x).hex(), "y": curve.le(y).hex()}


def verify_isogeny(pari, curve, montgomery, generator_m, generator_e):
    require(curve.phi(IDENTITY) is None and curve.phi(TORSION_2) is None
            and curve.phi(TORSION_4) == (0, 0), "incorrect isogeny on Edwards torsion")
    require(curve.affine(curve.mul(2, TORSION_4)) == (0, curve.p - 1),
            "incorrect Edwards order-four point")

    n = curve.n
    scalars = (0, 1, 2, 3, 17, n // 2, n - 1, n, n + 1)
    multiples = {scalar: curve.mul(scalar, generator_e) for scalar in scalars}
    for scalar, point in multiples.items():
        expected = pari_point(pari.ellmul(montgomery, generator_m, scalar))
        require(curve.on_edwards(point) and curve.phi(point) == expected,
                f"Edwards multiplication or isogeny failed for scalar {scalar}")
        require(curve.ladder(scalar, generator_m[0]) == (expected[0] if expected else 0),
                f"Montgomery ladder disagrees with PARI for scalar {scalar}")

    torsion = (IDENTITY, TORSION_4, TORSION_2, curve.mul(3, TORSION_4))
    samples = [curve.add(multiples[s], t) for s in (0, 1, 17) for t in torsion]
    for first in samples:
        for second in samples:
            left, right = curve.phi(first), curve.phi(second)
            expected = pari_point(pari.elladd(montgomery, left or [0], right or [0]))
            require(curve.phi(curve.add(first, second)) == expected, "isogeny is not additive")
    return multiples


def verify_decaf_point(curve, point):
    require(curve.on_edwards(point), "Decaf representative is off the Edwards curve")
    encoding = curve.decaf_compress(point)
    decoded = curve.decaf_decompress(encoding)
    for candidate in (point, decoded):
        require(curve.on_edwards(candidate)
                and curve.affine(curve.mul(curve.n, candidate)) in ((0, 1), (0, curve.p - 1)),
                "Decaf representative is outside twice the Edwards group")
        require(curve.decaf_equals(point, candidate) and curve.decaf_compress(candidate) == encoding,
                "Decaf round trip changed the element")

    representatives = [curve.add(point, TORSION_2)]
    representatives.extend(tuple(scale * x % curve.p for x in point) for scale in (2, -1, curve.k))
    for equivalent in representatives:
        require(curve.decaf_equals(equivalent, decoded)
                and curve.decaf_compress(equivalent) == encoding
                and curve.decaf_to_montgomery(equivalent) == curve.decaf_to_montgomery(decoded),
                "Decaf depends on projective scaling or choice of torsion representative")
    x, y, z, t = point
    require(curve.decaf_equals(curve.add(point, IDENTITY), point)
            and curve.decaf_equals(curve.add(point, (-x, y, z, -t)), IDENTITY),
            "Decaf identity or inverse law failed")
    return encoding, decoded


def rejected_encodings(curve, generator_encoding):
    p = curve.p
    nonsquare = next(s for s in range(2, p, 2)
                     if curve.sqrt((1 + s * s)**2 - 4 * curve.d * s * s) is None)
    le, width = curve.le, curve.byte_len
    negative_generator = -int.from_bytes(generator_encoding, "little") % p
    cases = [
        (le(p), "noncanonical Decaf encoding"),
        (le(p + 1), "noncanonical Decaf encoding"),
        (bytes([0xff]) * width, "noncanonical Decaf encoding"),
        (le(1), "negative Decaf encoding"),
        (le(negative_generator), "negative Decaf encoding"),
        (le(nonsquare), "Decaf encoding has a nonsquare radicand"),
        (bytes(width - 1), "wrong Decaf encoding length"),
        (bytes(width + 1), "wrong Decaf encoding length"),
    ]
    for data, error in cases:
        try:
            curve.decaf_decompress(data)
        except ValueError as exc:
            require(str(exc) == error, f"incorrect Decaf rejection for {data.hex()}")
        else:
            raise ValueError(f"Decaf accepted invalid encoding {data.hex()}")
    return [{"encoding": data.hex(), "error": error} for data, error in cases]


def verify_decaf(curve, generator_m, multiples):
    le, width = curve.le, curve.byte_len
    subgroup_vectors = []
    for scalar, point in multiples.items():
        encoding, decoded = verify_decaf_point(curve, point)
        u = curve.decaf_to_montgomery(decoded)
        require(u == curve.decaf_to_montgomery(point) == curve.ladder(scalar, generator_m[0]),
                f"Decaf to Montgomery disagrees with the ladder for scalar {scalar}")
        require((encoding == bytes(width)) == (scalar % curve.n == 0),
                "Decaf identity has an incorrect encoding")
        for other_scalar, other in multiples.items():
            require(curve.decaf_equals(decoded, other) == (scalar % curve.n == other_scalar % curve.n),
                    "Decaf equality disagrees with subgroup arithmetic")
            require(curve.decaf_equals(curve.add(decoded, other), curve.add(point, other)),
                    "Decaf addition depends on the representative")
        subgroup_vectors.append({
            "scalar": le(scalar).hex(), "encoding": encoding.hex(),
            "decoded": affine_hex(curve, decoded), "u": le(u).hex(),
        })

    p = curve.p
    map_vectors = []
    for t in (0, 1, p - 1, p - 2, p // 2, *range(2, 8)):
        data = le(t)
        point = curve.decaf_map(data)
        encoding, _ = verify_decaf_point(curve, point)
        require(curve.decaf_equals(point, curve.decaf_map(le(-t % p))),
                "Decaf map depends on the sign of its input")
        if t in (1, p - 1):
            require(encoding == bytes(width), "exceptional Decaf input did not map to identity")
        map_vectors.append({"input": data.hex(), "encoding": encoding.hex()})

    inputs = (
        bytes(2 * width),
        le(1) + le(p - 1),
        le(2) + le(3),
        bytes([0xff]) * (2 * width),
        shake_256(curve.domain + b" uniform test vector").digest(2 * width),
    )
    uniform_vectors = []
    for data in inputs:
        first, second = data[:width], data[width:]
        reduced = le(int.from_bytes(first, "little") % p) + le(int.from_bytes(second, "little") % p)
        point = curve.decaf_from_uniform_bytes(data)
        encoding, _ = verify_decaf_point(curve, point)
        expected = curve.add(curve.decaf_map(first), curve.decaf_map(second))
        require(curve.decaf_equals(point, expected)
                and curve.decaf_equals(point, curve.decaf_from_uniform_bytes(reduced))
                and curve.decaf_equals(point, curve.decaf_from_uniform_bytes(second + first)),
                "uniform map failed splitting, reduction or symmetry")
        uniform_vectors.append({"input": data.hex(), "encoding": encoding.hex()})

    hashes = []
    for msg, dst in hash_vector_inputs(DECAF_DST):
        uniform = expand_message_xof(msg, dst, 2 * width)
        point = curve.decaf_hash_to_group(msg, dst)
        encoding, _ = verify_decaf_point(curve, point)
        require(curve.decaf_equals(point, curve.decaf_from_uniform_bytes(uniform)),
                "Decaf hash-to-group disagrees with uniform mapping")
        if dst == DECAF_DST:
            require(curve.decaf_equals(point, curve.decaf_hash_to_group(msg)), "incorrect default Decaf DST")
        hashes.append({"message": msg.hex(), "dst": dst.hex(), "uniform_bytes": uniform.hex(),
                       "encoding": encoding.hex()})

    invalid = rejected_encodings(curve, curve.decaf_compress(multiples[1]))
    return {"generator_multiples": subgroup_vectors, "invalid_encodings": invalid,
            "map": map_vectors, "from_uniform_bytes": uniform_vectors, "hash_to_group": hashes}


def verify_stealth(pari, curve, montgomery, generator_e):
    p, le, width = curve.p, curve.le, curve.byte_len
    bob = shake_256(b"X416 stealth Bob").digest(width)
    covered, characters, failure = set(), set(), None
    vectors = []
    for attempt in range(256):
        alice = shake_256(b"X416 stealth Alice" + bytes([attempt])).digest(width)
        k = curve.clamp_x416(alice)
        point = curve.phi(curve.mul(k, generator_e))
        base_u = curve.x416_base(alice)
        require(base_u == (point[0] if point else 0), "X416 base ladder disagrees with the isogeny")
        shared = curve.x416(bob, base_u)
        for neg_p in (0, 1):
            base_pt = None if point is None else (point[0], (-point[1] % p) if neg_p else point[1])
            for coset in range(4):
                shift = pari.ellmul(montgomery, curve.Q_4, coset)
                shifted = pari_point(pari.elladd(montgomery, base_pt or [0], shift))
                if shifted is None:
                    require(curve.ell2_encode_stealth(alice, coset | (neg_p << 3)) is None,
                            "Elligator 2 encoded Montgomery infinity")
                    continue
                u, v = shifted
                character = legendre(u, p)
                if character == p - 1:
                    character = -1
                for sign_bit in (0, 1):
                    if (coset, sign_bit, neg_p) in covered and failure is not None:
                        continue
                    tweak = coset | (sign_bit << 2) | (neg_p << 3)
                    r_bytes = curve.ell2_encode_stealth(alice, tweak)
                    vector = {
                        "secret_bytes": alice.hex(), "tweak_byte": tweak,
                        "coset": coset, "sign_bit": sign_bit, "neg_p": neg_p,
                        "base_u": le(base_u).hex(), "u": le(u).hex(), "v": le(v).hex(),
                        "legendre_u": character, "r": None if r_bytes is None else r_bytes.hex(),
                    }
                    if r_bytes is None:
                        require(curve.ell2_encode(u, bool(v & 1)) is None,
                                "stealth encoder rejected an encodable point")
                        if failure is None:
                            failure = vector
                        continue
                    r = int.from_bytes(r_bytes, "little")
                    r_abs = curve.ell2_encode(u, bool(v & 1))
                    require(r_abs is not None and r == (-r_abs % p if sign_bit else r_abs),
                            "incorrect stealth representative sign")
                    require(curve.ell2_encode_stealth(alice, tweak | 0xF0) == r_bytes,
                            "stealth representative changed with unused tweak bits")
                    decoded = curve.ell2_decode(r)
                    require(decoded == u and curve.x416(bob, decoded) == shared,
                            "stealth representative changed the public point or shared secret")
                    if (coset, sign_bit, neg_p) not in covered:
                        covered.add((coset, sign_bit, neg_p))
                        characters.add(character)
                        vectors.append({**vector, "peer_secret_bytes": bob.hex(), "shared_secret": le(shared).hex()})
        if len(covered) == 16 and failure is not None:
            break
    require(len(covered) == 16 and characters == {-1, 1} and failure is not None,
            "stealth vectors lack a coset, representative sign, negation, Legendre symbol or rejection")
    return [*vectors, failure]


def verify_elligator(pari, curve, montgomery, generator, generator_e):
    p, le = curve.p, curve.le
    decoding = []
    for r in (0, 1, p - 1, 2, p - 2, p // 2, *range(3, 9)):
        u = curve.ell2_decode(r)
        require(curve.ell2_decode(-r) == u, "Elligator 2 depends on the representative sign")
        require(curve.sqrt(curve.montgomery_rhs(u)) is not None,
                "Elligator 2 decoded outside the Montgomery curve")
        if r in (1, p - 1):
            require(u == 0, "Elligator 2 denominator-zero branch did not return zero")
        decoding.append({"r": le(r).hex(), "u": le(u).hex()})

    encoding = []
    outcomes = set()
    for scalar in range(1, curve.n):
        u, affine_v = pari_point(pari.ellmul(montgomery, generator, scalar))
        for v in (affine_v, p - affine_v):
            v_is_neg = bool(v & 1)
            r = curve.ell2_encode(u, v_is_neg)
            outcomes.add((v_is_neg, r is not None))
            if r is not None:
                require(r % 2 == 0 and curve.ell2_decode(r) == curve.ell2_decode(-r) == u,
                        "Elligator 2 encoding did not round trip")
                first = -curve.A * pow((1 - r * r) % p, -1, p) % p
                expected_first = (-u - curve.A) % p if v_is_neg else u
                require(first == expected_first, "Elligator 2 encoding used the wrong Montgomery branch")
            encoding.append({
                "scalar": le(scalar).hex(),
                "u": le(u).hex(),
                "v": le(v).hex(),
                "v_is_neg": v_is_neg,
                "r": None if r is None else le(r).hex(),
            })
        if scalar >= 4 and len(outcomes) == 4:
            break
    require(len(outcomes) == 4, "Elligator 2 tests did not cover both signs and outcomes")

    for u in (0, -curve.A % p):
        for v_is_neg in (False, True):
            require(curve.ell2_encode(u, v_is_neg) is None, "exceptional Elligator 2 input encoded")
            encoding.append({"u": le(u).hex(), "v_is_neg": v_is_neg, "r": None})
    return {"encode": encoding, "decode": decoding,
            "stealth_keypairs": verify_stealth(pari, curve, montgomery, generator_e)}


def field_vectors(curve):
    p, le, width = curve.p, curve.le, curve.byte_len
    high = int.from_bytes(shake_256(curve.domain + b" field test vector").digest(width), "little") % p
    small = min(curve.A, 2**32 - 1)
    pairs = ((0, 1), (1, p - 1), (p - 2, p - 1), (p - 1, p - 1),
             (2, 21), (p - 21, p - 2), (high, p - 1), (high, high))
    arithmetic = []
    for a, b in pairs:
        arithmetic.append({
            "a": le(a).hex(), "b": le(b).hex(),
            "add": le((a + b) % p).hex(), "sub": le((a - b) % p).hex(), "neg": le(-a % p).hex(),
            "double": le(2 * a % p).hex(), "mul": le(a * b % p).hex(),
            "square": le(a * a % p).hex(), "mul_small": le(a * small % p).hex(),
            "pow_p_minus_3_div_4": le(pow(a, (p - 3) // 4, p)).hex(),
            "inverse": le(curve.inverse(a)).hex(),
            "is_zero": a == 0, "is_negative": bool(a & 1),
            "ct_abs": le(curve.ct_abs(a)).hex(),
        })
    inputs = (0, p - 1, p, p + 1, 1 << (8 * width - 1), (1 << (8 * width)) - 1)
    encodings = [{"input": le(x).hex(), "canonical": x < p, "reduced": le(x % p).hex()}
                 for x in inputs]

    nonsquare = curve.d % p
    sqrt_ratio = []
    for u, v in ((0, 0), (0, 1), (1, 0), (1, 1), (nonsquare, 1), (1, nonsquare), (4, 9)):
        was_sq, r = curve.sqrt_ratio_m1(u, v)
        expected = curve.sqrt(u * pow(v, -1, p)) if v else None
        require(was_sq == (expected is not None) and r % 2 == 0,
                "incorrect square-root ratio flag or sign")
        if v:
            require(r * r * v % p == (u if was_sq else -u % p),
                    "incorrect square-root ratio")
        else:
            require(r == 0, "square-root ratio with zero denominator must return zero")
        sqrt_ratio.append({"u": le(u).hex(), "v": le(v).hex(), "was_square": was_sq, "r": le(r).hex()})
    batch_invert = [
        {"input": [le(x).hex() for x in values],
         "output": [le(pow(x, -1, p) if x else 0).hex() for x in values]}
        for values in ((), (0,), (1, 2, 3), (0, 2, 0, high, 2, p - 1, 0))
    ]
    return {"mul_small_constant": small, "arithmetic": arithmetic, "encodings": encodings,
            "sqrt_ratio_m1": sqrt_ratio, "batch_invert": batch_invert}


def verify_ladder(pari, curve, montgomery, generator_m, multiples):
    p = curve.p
    le = curve.le
    twist = pari.ellinit([0, -curve.A, 0, 1, 0], p)

    def reference(scalar, u):
        rhs = curve.montgomery_rhs(u)
        v = curve.sqrt(rhs)
        if v is None:
            point = pari_point(pari.ellmul(twist, (-u % p, curve.sqrt(-rhs)), scalar))
            return -point[0] % p if point else 0
        point = pari_point(pari.ellmul(montgomery, (u, v), scalar))
        return point[0] if point else 0

    u_g = generator_m[0]
    twist_u = next(u for u in range(2, p) if curve.sqrt(curve.montgomery_rhs(u)) is None)
    top_bit = 1 << (p.bit_length() - 1)
    pairs = [(s, u_g) for s in (*multiples, top_bit, 2 * top_bit - 1)]
    pairs.extend((s, u) for u in (0, 1, p - 1, twist_u) for s in (0, 1, 2, 3, curve.n - 1))
    vectors = []
    for scalar, u in pairs:
        result = curve.ladder(scalar, u)
        require(result == reference(scalar, u), f"incorrect ladder output for scalar {scalar}, u={u}")
        vectors.append({"scalar": le(scalar).hex(), "u": le(u).hex(), "result": le(result).hex()})

    # RFC 7748 iteration swaps the previous scalar into the u input each round.
    scalar = u = u_g
    outputs = []
    for step in range(1, 1001):
        result = curve.ladder(scalar, u)
        require(result == reference(scalar, u), f"incorrect ladder output at iteration {step}")
        scalar, u = result, scalar
        if step in (1, 1000):
            outputs.append({"iterations": step, "result": le(scalar).hex()})
    return {"scalar_bits": p.bit_length(), "ladder": vectors,
            "iterated_ladder": {"initial_scalar": le(u_g).hex(), "initial_u": le(u_g).hex(),
                                "outputs": outputs}}


def schnorr_vector(key, message, signature, context):
    return {
        "public_key": key.hex(), "message": message.hex(),
        "signature": signature.hex(), "context": context.hex(),
    }


def half_agg_vector(curve, generator, signed_entries):
    commitments, response = half_aggregate(curve, signed_entries)
    entries = [(key, message, ctx) for key, message, _, ctx in signed_entries]
    require(verify_half_aggregate(curve, generator, entries, commitments, response),
            "half-aggregate round trip failed")
    changed = curve.le((int.from_bytes(response, "little") + 1) % curve.n)
    require(not verify_half_aggregate(curve, generator, entries, commitments, changed),
            "half-aggregate accepted a changed response")
    return {
        "entries": [schnorr_vector(*entry) for entry in signed_entries],
        "commitments": [r.hex() for r in commitments],
        "response": response.hex(),
    }


def verify_schnorr(curve, generator):
    le, width = curve.le, curve.byte_len
    cases = (
        (bytes(width), b"", b""),
        (bytes(range(width)), b"SolSig416\x00\xff", b"reference vectors"),
        (bytes([0xa5]) * width, b"batch entry", b"\x00\xff"),
        (bytes([0x5a]) * width, b"maximum context length", bytes(range(255))),
    )
    entries = []
    for seed, message, context in cases:
        key, signature = schnorr_sign(curve, generator, seed, message, context)
        entry = (key, message, signature, context)
        require(schnorr_verify(curve, generator, *entry), "Schnorr round trip failed")
        entries.append(entry)
    signatures = [{"seed": seed.hex(), **schnorr_vector(*entry)}
                  for (seed, _, _), entry in zip(cases, entries, strict=True)]

    key, message, signature, context = entries[1]
    seed = cases[1][0]
    hedged_entries = []
    hedged_signatures = []
    for aux_rand in (bytes(width), bytes([0xa5]) * width):
        hedged_key, hedged_signature = schnorr_sign_hedged(curve, generator, seed, message, aux_rand, context)
        entry = (hedged_key, message, hedged_signature, context)
        require(hedged_key == key and schnorr_verify(curve, generator, *entry),
                "hedged Schnorr round trip failed")
        require(hedged_signature != signature and all(hedged_signature != other[2] for other in hedged_entries),
                "hedged Schnorr did not separate its nonce inputs")
        hedged_entries.append(entry)
        hedged_signatures.append({"seed": seed.hex(), "aux_rand": aux_rand.hex(), **schnorr_vector(*entry)})
    for aux_rand in (bytes(width - 1), bytes(width + 1)):
        try:
            schnorr_sign_hedged(curve, generator, seed, message, aux_rand, context)
        except ValueError as exc:
            require(str(exc) == "wrong Schnorr auxiliary randomness length", "incorrect Schnorr rejection")
        else:
            raise ValueError("hedged Schnorr accepted invalid auxiliary randomness length")

    commitment = signature[:width]
    scalar = int.from_bytes(signature[width:], "little")
    invalid = [
        ("wrong message", key, message + b"\x00", signature, context),
        ("wrong context", key, message, signature, context + b"\x00"),
        ("context too long", key, message, signature, bytes(256)),
        ("negative commitment", key, message, le(1) + signature[width:], context),
        ("noncanonical commitment", key, message, le(curve.p) + signature[width:], context),
        ("noncanonical public key", le(curve.p), message, signature, context),
        ("noncanonical scalar", key, message, commitment + le(curve.n), context),
        ("noncanonical equivalent scalar", key, message, commitment + le(scalar + curve.n), context),
        ("changed scalar", key, message, commitment + le((scalar + 1) % curve.n), context),
    ]
    other_key, _, other_signature, _ = entries[0]
    invalid.extend((
        ("different public key", other_key, message, signature, context),
        ("different commitment", key, message, other_signature[:width] + signature[width:], context),
    ))
    forged_scalar = 7
    forged_point = curve.mul(forged_scalar, generator)
    forged_commitment = curve.decaf_compress(forged_point)
    forged_signature = forged_commitment + le(forged_scalar)
    identity_key = bytes(width)
    require(curve.decaf_equals(
        forged_point,
        curve.add(curve.decaf_decompress(forged_commitment), curve.decaf_decompress(identity_key)),
    ), "Schnorr identity-key forgery fixture does not satisfy the unchecked equation")
    forgery = (identity_key, b"identity key forgery", forged_signature, b"")
    invalid.append(("identity public key forgery", *forgery))
    for name, *entry in invalid:
        require(not schnorr_verify(curve, generator, *entry), f"Schnorr accepted tampering ({name})")

    # Fixed weights make the published vector reproducible. The checker samples
    # independent weights from the system CSPRNG for each actual verification.
    entries.extend(hedged_entries)
    weight_bytes = 16
    limit = min(curve.n, BATCH_WEIGHT_LIMIT)
    material = shake_256(TAG + b"/batch-vector-weights").digest(weight_bytes * len(entries))
    weights = [int.from_bytes(material[i:i + weight_bytes], "little") % (limit - 1) + 1
               for i in range(0, len(material), weight_bytes)]
    terms = [schnorr_terms(curve, *entry) for entry in entries]
    require(schnorr_batch_equation(curve, generator, terms, weights)
            and schnorr_verify_batch(curve, generator, entries),
            "Schnorr rejected a valid batch")

    invalid_entry = (key, message, commitment + le((scalar + 1) % curve.n), context)
    changed_batch = [entries[0], invalid_entry, *entries[2:]]
    changed_terms = [schnorr_terms(curve, *entry) for entry in changed_batch]
    require(not schnorr_batch_equation(curve, generator, changed_terms, weights)
            and not schnorr_verify_batch(curve, generator, changed_batch),
            "Schnorr accepted a tampered batch")
    require(not schnorr_verify_batch(curve, generator, [*entries[:3], forgery, *hedged_entries]),
            "Schnorr accepted an identity-key forgery in a batch")
    require(not schnorr_verify_batch(curve, generator, []), "Schnorr accepted an empty batch")
    return {
        "domain": TAG.decode("ascii"),
        "hash_bytes": 2 * width,
        "prefix_bytes": width,
        "signatures": signatures,
        "hedged_signatures": hedged_signatures,
        "invalid": [{"case": name, **schnorr_vector(*entry)} for name, *entry in invalid],
        "batch": {
            "entries": [schnorr_vector(*entry) for entry in entries],
            "weights": [weight.to_bytes(weight_bytes, "little").hex() for weight in weights],
            "invalid": [
                {"index": 1, "case": "changed scalar", **schnorr_vector(*invalid_entry)},
                {"index": 3, "case": "identity public key forgery", **schnorr_vector(*forgery)},
            ],
        },
        "half_aggregation": [
            half_agg_vector(curve, generator, entries[:1]),
            half_agg_vector(curve, generator, entries),
        ],
    }


def verify(pari, document, *, self_test=False):
    params, curve, montgomery, generator_m, generator_e = verify_parameters(pari, document, self_test=self_test)
    multiples = verify_isogeny(pari, curve, montgomery, generator_m, generator_e)
    vectors = {
        "version": 1,
        "curve": curve.name,
        "byte_len": curve.byte_len,
        "encoding": f"{curve.byte_len}-byte little-endian field elements and scalars, encoded as hex",
        "p": curve.le(curve.p).hex(), "k": curve.k, "n": curve.le(curve.n).hex(),
        "constants": {
            "Q_4": params["Q_4"],
            "G_E": params["G_E"],
            "G_Decaf": params["G_Decaf"],
            "decaf_constants": params["decaf_constants"],
        },
        "field": field_vectors(curve),
        "edwards_scalar_mul": [{"scalar": curve.le(s).hex(), **affine_hex(curve, point)}
                               for s, point in multiples.items()],
        "solidus": verify_decaf(curve, generator_m, multiples),
        "montgomery": verify_ladder(pari, curve, montgomery, generator_m, multiples),
        "elligator2": verify_elligator(pari, curve, montgomery, generator_m, generator_e),
        "solsig416": verify_schnorr(curve, generator_e),
    }
    return params, vectors


def self_test(pari):
    verify_field(pari, P416)
    # RFC 9380 Appendix K.6, first SHAKE256 expander vector.
    dst = b"QUUX-V01-CS02-with-expander-SHAKE256"
    expected = bytes.fromhex("2ffc05c48ed32b95d72e807f6eab9f7530dd1c2f013914c8fed38c5ccc15ad76")
    require(expand_message_xof(b"", dst, 32) == expected, "RFC 9380 SHAKE256 vector disagrees")

    # RFC 9496 Appendix B.3, first Decaf448 uniform derivation vector.
    # https://www.rfc-editor.org/rfc/rfc9496.html#appendix-B.3
    n448 = 2**446 - 13_818_066_809_895_115_352_007_386_748_515_426_880_336_692_474_882_178_609_894_547_503_885
    ed448 = Curve("curve448", 2**448 - 2**224 - 1, 39_081, n448)
    data = bytes.fromhex(
        "cbb8c991fd2f0b7e1913462d6463e4fd2ce4ccdd28274dc2ca1f4165"
        "d5ee6cdccea57be3416e166fd06718a31af45a2f8e987e301be59ae6"
        "673e963001dbbda80df47014a21a26d6c7eb4ebe0312aa6fffb8d1b2"
        "6bc62ca40ed51f8057a635a02c2b8c83f48fa6a2d70f58a1185902c0"
    )
    encoded = bytes.fromhex(
        "0c709c9607dbb01c94513358745b7c23953d03b33e39c7234e268d1d"
        "6e24f34014ccbc2216b965dd231d5327e591dc3c0e8844ccfd568848"
    )
    derived = ed448.decaf_from_uniform_bytes(data)
    require(verify_decaf_point(ed448, derived)[0] == encoded, "RFC 9496 Decaf448 vector disagrees")
    # A byte-aligned prime lets the X416 clamp use the top bit of the last byte.
    fixture = {
        "curve": "self-test", "byte_len": 2,
        "p": SELF_TEST_P, "k": 54, "d": -54, "A": 218, "a24": 54,
        "curve_order": 65_684, "twist_order": 65_356, "n": 16_421, "n_twist": 16_339,
        "twist_cofactor": 4, "min_twist_bits": 0, "trace": -164, "cm_discriminant": -58_795,
        "embedding_degree": 16_420, "twist_embedding_degree": 16_338,
        "basepoint": {"u": 3, "v": 1_916},
    }
    params, vectors = verify(pari, fixture, self_test=True)
    require(params["G_E"] == {"x": 57_951, "y": 24_656} and params["G_Decaf"] == "e0c3",
            "small-field generator differs from the known value")
    return params, vectors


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
            print(f"Solidus416 self-test passed (p={SELF_TEST_P}, k={params['k']}).")
        else:
            print(f"Solidus416 verification passed (k={params['k']}).")
        return 0
    except (ImportError, OSError, RuntimeError, ValueError) as exc:
        print(f"Verification failed: {exc}", file=sys.stderr)
        return 2
    except KeyboardInterrupt:
        print("Verification interrupted.", file=sys.stderr)
        return 130


if __name__ == "__main__":
    sys.exit(main())

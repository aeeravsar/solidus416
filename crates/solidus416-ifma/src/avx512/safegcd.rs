//! Single-lane field inversion for the AVX-512 backend.

use super::field::{Limbs, MASK};

const MODULUS: Limbs = [MASK, MASK, MASK, MASK, MASK - 1, MASK, MASK, MASK];
const DIVSTEP_RADIX: u32 = 62;
const DIVSTEP_MASK: i64 = (1 << DIVSTEP_RADIX) - 1;
const DIVSTEP_MODULUS: [i64; 7] = [
    DIVSTEP_MASK,
    DIVSTEP_MASK,
    DIVSTEP_MASK,
    DIVSTEP_MASK - (1 << 22),
    DIVSTEP_MASK,
    DIVSTEP_MASK,
    (1 << 44) - 1,
];

/// Inverts weak radix-2^52 limbs, mapping zero to zero.
///
/// Each input limb may be as large as `2^52 + 2^20`.
#[inline(never)]
pub(super) fn invert_limbs_safegcd(limbs: &Limbs) -> Limbs {
    let [x0, x1, x2, x3, x4, x5, x6, x7] = canonical(*limbs);
    let mut f = DIVSTEP_MODULUS;
    let mut g = [
        (x0 | x1 << 52) as i64 & DIVSTEP_MASK,
        (x1 >> 10 | x2 << 42) as i64 & DIVSTEP_MASK,
        (x2 >> 20 | x3 << 32) as i64 & DIVSTEP_MASK,
        (x3 >> 30 | x4 << 22) as i64 & DIVSTEP_MASK,
        (x4 >> 40 | x5 << 12) as i64 & DIVSTEP_MASK,
        (x5 >> 50 | x6 << 2 | x7 << 54) as i64 & DIVSTEP_MASK,
        (x7 >> 8) as i64,
    ];
    let mut d = [0; 7];
    let mut e = [1, 0, 0, 0, 0, 0, 0];
    let mut delta = 1;
    // Bernstein-Yang, "Fast constant-time gcd computation and modular
    // inversion", Section 11. The 1240 divsteps exceed the 416-bit bound of 1202.
    // Throughout, f = d * input and g = e * input modulo p.
    for _ in 0..20 {
        let (next_delta, u, v) = divsteps_62(delta, f[0], g[0]);
        delta = next_delta;
        (f, g) = (divstep_row(u, &f, &g, 0), divstep_row(v, &f, &g, 0));
        (d, e) = (
            divstep_row(u, &d, &e, modulus_factor(u, d[0], e[0])),
            divstep_row(v, &d, &e, modulus_factor(v, d[0], e[0])),
        );
    }
    // f = +/-1 for nonzero inputs. For zero, f = p and d stays zero.
    divstep_output(d, 1 | (f[6] >> 63))
}

#[inline]
fn canonical(mut limbs: Limbs) -> Limbs {
    let mut carry = 0;
    for limb in &mut limbs {
        carry = limb.wrapping_add(carry);
        *limb = carry & MASK;
        carry >>= 52;
    }
    // Fold the carry using 2^416 = 2^208 + 1 mod p. If it was set,
    // the first pass left the top limb small enough to absorb another carry.
    limbs[0] = limbs[0].wrapping_add(carry);
    limbs[4] = limbs[4].wrapping_add(carry);
    carry = 0;
    for limb in &mut limbs {
        carry = limb.wrapping_add(carry);
        *limb = carry & MASK;
        carry >>= 52;
    }

    let mut diff = [0; 8];
    let mut borrow = 0;
    for ((out, limb), modulus) in diff.iter_mut().zip(limbs).zip(MODULUS) {
        let word = limb.wrapping_sub(modulus.wrapping_add(borrow));
        *out = word & MASK;
        borrow = word >> 63;
    }
    let keep = core::hint::black_box(borrow.wrapping_neg());
    for (limb, difference) in limbs.iter_mut().zip(diff) {
        *limb = difference ^ (keep & (*limb ^ difference));
    }
    limbs
}

#[inline(never)]
fn divsteps_62(mut delta: i64, mut f: i64, mut g: i64) -> (i64, [i64; 2], [i64; 2]) {
    let (mut u, mut v, mut q, mut r) = (1i64, 0i64, 0i64, 1i64);
    for _ in 0..DIVSTEP_RADIX {
        let odd = (g & 1).wrapping_neg();
        let swap = core::hint::black_box(odd & !(delta.wrapping_sub(1) >> 63));
        delta = (delta ^ swap).wrapping_sub(swap).wrapping_add(1);
        // Only the low bits matter for parity in the remaining divsteps.
        let next_g = g.wrapping_add((f ^ swap).wrapping_sub(swap) & odd) >> 1;
        f ^= (f ^ g) & swap;
        g = next_g;
        let next_q = q.wrapping_add((u ^ swap).wrapping_sub(swap) & odd);
        let next_r = r.wrapping_add((v ^ swap).wrapping_sub(swap) & odd);
        u = (u ^ ((u ^ q) & swap)) << 1;
        v = (v ^ ((v ^ r) & swap)) << 1;
        q = next_q;
        r = next_r;
    }
    (delta, [u, v], [q, r])
}

#[inline]
fn modulus_factor([u, v]: [i64; 2], d: i64, e: i64) -> i64 {
    // Since p = -1 mod 2^62, this multiple of p zeros the low word.
    // Center the multiplier so its absolute value is at most 2^61.
    (u.wrapping_mul(d).wrapping_add(v.wrapping_mul(e)) << 2) >> 2
}

#[inline]
fn divstep_row([u, v]: [i64; 2], f: &[i64; 7], g: &[i64; 7], m: i64) -> [i64; 7] {
    // Each matrix row has L1 norm at most 2^62. The limb products with
    // the row and the centered modulus factor fit in a signed i128.
    let (u, v, m) = (i128::from(u), i128::from(v), i128::from(m));
    let mut out = [0; 7];
    let mut carry = 0;
    for i in 0..7 {
        let word = u
            .wrapping_mul(i128::from(f[i]))
            .wrapping_add(v.wrapping_mul(i128::from(g[i])))
            .wrapping_add(m.wrapping_mul(i128::from(DIVSTEP_MODULUS[i])))
            .wrapping_add(carry);
        out[i] = word as i64 & DIVSTEP_MASK;
        carry = word >> DIVSTEP_RADIX;
    }
    // The low output limb is zero. Dropping it divides by 2^62.
    [out[1], out[2], out[3], out[4], out[5], out[6], carry as i64]
}

#[inline]
fn divstep_output(d: [i64; 7], sign: i64) -> Limbs {
    // The coefficients start at 0 and 1. Each batch adds at most p/2 to
    // their maximum magnitude, so adding 11p makes the result positive.
    let mut limbs = [0; 7];
    let mut carry = 0;
    for i in 0..7 {
        let word = i128::from(sign.wrapping_mul(d[i]))
            .wrapping_add(11 * i128::from(DIVSTEP_MODULUS[i]))
            .wrapping_add(carry);
        limbs[i] = word as u64 & DIVSTEP_MASK as u64;
        carry = word >> DIVSTEP_RADIX;
    }
    let [a, b, c, d, e, f, g] = limbs;
    let high = g >> 44;
    canonical([
        (a & MASK).wrapping_add(high),
        (a >> 52 | b << 10) & MASK,
        (b >> 42 | c << 20) & MASK,
        (c >> 32 | d << 30) & MASK,
        ((d >> 22 | e << 40) & MASK).wrapping_add(high),
        (e >> 12 | f << 50) & MASK,
        (f >> 2) & MASK,
        (f >> 54 | g << 8) & MASK,
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::portable::field::{ONE, ZERO, add_limbs, invert_limbs, to_bytes};

    #[test]
    fn inversion_matches_portable_fermat() {
        const B: u64 = 1 << 52;
        const WEAK_BOUND: u64 = B + (1 << 20);
        let mut p_minus_one = MODULUS;
        p_minus_one[0] -= 1;
        let mut p_plus_one = MODULUS;
        p_plus_one[0] += 1;
        let cases = [
            ZERO,
            ONE,
            p_minus_one,
            MODULUS,
            p_plus_one,
            [MASK; 8],
            [WEAK_BOUND - 1; 8],
            [WEAK_BOUND; 8],
        ];
        let mut state = 0x7b35_ed6b_ff83_6466u64;
        let random = (0..128).map(|_| {
            core::array::from_fn(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                // Also exercise a single excess limb followed by a carry chain.
                match state & 7 {
                    0 => WEAK_BOUND - (state >> 7 & ((1 << 20) - 1)),
                    1 => MASK,
                    _ => state & MASK,
                }
            })
        });
        for limbs in cases.into_iter().chain(random) {
            let low = limbs.map(|limb| limb & MASK);
            let mut high = limbs.map(|limb| limb >> 52);
            high.rotate_right(1);
            high[4] += high[0]; // The carry at bit 416 folds into bits 0 and 208.
            let expected = invert_limbs(&add_limbs(&low, &high));
            assert_eq!(
                invert_limbs_safegcd(&limbs),
                crate::portable::field::decode_limbs(&to_bytes(&expected)),
                "limbs: {limbs:x?}"
            );
        }
        assert_eq!(invert_limbs_safegcd(&ZERO), ZERO);
        assert_eq!(invert_limbs_safegcd(&MODULUS), ZERO);
    }
}

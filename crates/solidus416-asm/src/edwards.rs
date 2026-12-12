//! Complete untwisted Edwards (`a = 1, d = -44875`) and 4-isogenous twisted
//! Edwards (`a = -1, d' = -44876`) arithmetic on BMI2+ADX+AVX2.

use subtle::ConstantTimeEq;
use zeroize::{Zeroize, Zeroizing};

use crate::EdwardsPoint;
use crate::basepoint_table::{BASEPOINT_COMB, BASEPOINT_ODD, TwistedAffineNiels};
use crate::field::{FeAsm, Loose};

const MINUS_D: u16 = 44875;
const MINUS_D_TWISTED: u16 = 44876;
const COMB_ROWS: usize = 14;
const WINDOW_WIDTH: usize = 5;
const WINDOW_BUCKETS: usize = 1 << (WINDOW_WIDTH - 1);
const SCALAR_BITS: usize = 414;
const SCALAR_WINDOWS: usize = (SCALAR_BITS + 1).div_ceil(WINDOW_WIDTH);
const WNAF_BITS: usize = 417;

/// Subgroup order `n` in seven little-endian 64-bit limbs (`n < 2^414`).
const ORDER_N: [u64; 7] = [
    0xb2a5_6446_a812_1c4d,
    0x3eb0_603a_9b67_215f,
    0x8073_4c25_116b_c64c,
    0xffff_ffff_ffff_8b74,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0x0000_0000_3fff_ffff,
];

/// Computes `scalar * 4^-1 mod n` in constant time for any 52-byte integer.
#[inline]
pub(crate) fn div4_mod_n(bytes: &[u8; 52]) -> [u8; 52] {
    let mut limbs = [0u64; 7];
    let mut i = 0;
    while i < 6 {
        let mut word = [0u8; 8];
        word.copy_from_slice(&bytes[i * 8..(i + 1) * 8]);
        limbs[i] = u64::from_le_bytes(word);
        i += 1;
    }
    let mut top = [0u8; 8];
    top[..4].copy_from_slice(&bytes[48..52]);
    limbs[6] = u64::from_le_bytes(top);

    // Since `2^416 < 5 * n`, four constant-time conditional subtractions of `n`
    // reduce any 52-byte integer into `[0, n - 1]`.
    let mut step = 0;
    while step < 4 {
        let mut diff = [0u64; 7];
        let mut borrow = 0u64;
        let mut j = 0;
        while j < 7 {
            let (d1, b1) = limbs[j].overflowing_sub(ORDER_N[j]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            diff[j] = d2;
            borrow = u64::from(b1) + u64::from(b2);
            j += 1;
        }
        // Select `diff` iff `borrow == 0` (`limbs >= ORDER_N`).
        let keep_limbs = core::hint::black_box(borrow).wrapping_neg();
        let take_diff = !keep_limbs;
        let mut k = 0;
        while k < 7 {
            limbs[k] = (limbs[k] & keep_limbs) | (diff[k] & take_diff);
            k += 1;
        }
        step += 1;
    }

    // Two constant-time halvings modulo odd `n`: `(x + odd * n) >> 1`.
    let mut half = 0;
    while half < 2 {
        let add_mask = core::hint::black_box(limbs[0] & 1).wrapping_neg();
        let mut carry = 0u64;
        let mut j = 0;
        while j < 7 {
            let (s1, c1) = limbs[j].overflowing_add(ORDER_N[j] & add_mask);
            let (s2, c2) = s1.overflowing_add(carry);
            limbs[j] = s2;
            carry = u64::from(c1) + u64::from(c2);
            j += 1;
        }
        let mut k = 0;
        while k < 6 {
            limbs[k] = (limbs[k] >> 1) | (limbs[k + 1] << 63);
            k += 1;
        }
        limbs[6] >>= 1;
        half += 1;
    }

    let mut out = [0u8; 52];
    let mut i = 0;
    while i < 6 {
        out[i * 8..(i + 1) * 8].copy_from_slice(&limbs[i].to_le_bytes());
        i += 1;
    }
    out[48..52].copy_from_slice(&limbs[6].to_le_bytes()[..4]);
    out
}

#[derive(Clone, Copy)]
pub(crate) struct Projective {
    pub(crate) x: FeAsm,
    pub(crate) y: FeAsm,
    pub(crate) z: FeAsm,
}

impl Projective {
    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn double_factors(&self) -> Completed {
        let a = self.x.square();
        let b = self.y.square();
        let z2 = self.z.square();
        Completed {
            e: self.x.add(&self.y).square().sub2(&a, &b),
            f: a.add_sub_double(&b, &z2),
            g: a.add(&b),
            h: a.sub(&b),
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn double(&mut self) {
        self.double_factors()
            .coordinates_to(&mut self.x, &mut self.y, &mut self.z);
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn double_to_extended(&self) -> Extended {
        self.double_factors().extended()
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn double_n_to_extended(&mut self, n: usize) -> Extended {
        for _ in 1..n {
            self.double();
        }
        self.double_to_extended()
    }
}

impl Zeroize for Projective {
    fn zeroize(&mut self) {
        self.x.0.zeroize();
        self.y.0.zeroize();
        self.z.0.zeroize();
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Extended {
    pub(crate) x: FeAsm,
    pub(crate) y: FeAsm,
    pub(crate) z: FeAsm,
    pub(crate) t: FeAsm,
}

impl Extended {
    pub(crate) const IDENTITY: Self = Self {
        x: FeAsm::ZERO,
        y: FeAsm::ONE,
        z: FeAsm::ONE,
        t: FeAsm::ZERO,
    };

    #[inline]
    pub(crate) fn from_public(point: &EdwardsPoint) -> Self {
        Self {
            x: FeAsm::from_limbs(point.x),
            y: FeAsm::from_limbs(point.y),
            z: FeAsm::from_limbs(point.z),
            t: FeAsm::from_limbs(point.t),
        }
    }

    #[inline]
    pub(crate) fn to_public(self) -> EdwardsPoint {
        // Portable callers and the public point constructor require 52-bit digits.
        EdwardsPoint {
            x: self.x.to_limbs(),
            y: self.y.to_limbs(),
            z: self.z.to_limbs(),
            t: self.t.to_limbs(),
        }
    }

    #[inline]
    fn projective(&self) -> Projective {
        Projective {
            x: self.x,
            y: self.y,
            z: self.z,
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn cached(&self) -> Cached {
        Cached {
            x: self.x,
            y: self.y,
            z: self.z,
            k_t: self.t.mul_small(MINUS_D),
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn add_factors(&self, x: &FeAsm, y: &FeAsm, k_t: &FeAsm, d: &FeAsm) -> Completed {
        let a = self.x.mul(x);
        let b = self.y.mul(y);
        let c = self.t.mul(k_t);
        Completed {
            e: self.x.add(&self.y).mul(&x.add(y)).sub2(&a, &b),
            f: d.add(&c),
            g: d.sub(&c),
            h: b.sub(&a),
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn add_cached_factors(&self, rhs: &Cached) -> Completed {
        self.add_factors(&rhs.x, &rhs.y, &rhs.k_t, &self.z.mul(&rhs.z))
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn add_cached(&self, rhs: &Cached) -> Self {
        self.add_cached_factors(rhs).extended()
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    pub(crate) fn add(&self, rhs: &Self) -> Self {
        self.add_cached(&rhs.cached())
    }

    /// Complete, pole-free 4-isogeny `E_{1, -44875}(F_p) -> E_{-1, -44876}[n]`.
    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn iso_to_twisted(&self) -> TwistedExtended {
        let a = self.x.square();
        let b = self.y.square();
        let z2 = self.z.square();
        let e = self.t.mul(&self.z).double();
        let b_plus_a = b.add(&a);
        let d1 = b.sub(&a);
        let d2 = z2.double_sub2(&a, &b);
        TwistedExtended {
            x: e.mul(&d2),
            y: b_plus_a.mul(&d1),
            z: d1.mul(&d2),
            t: e.mul(&b_plus_a),
        }
    }
}

impl Zeroize for Extended {
    fn zeroize(&mut self) {
        self.x.0.zeroize();
        self.y.0.zeroize();
        self.z.0.zeroize();
        self.t.0.zeroize();
    }
}

// Addition and doubling produce the same four factors. The T coordinate
// is only needed when the next operation is an addition.
struct Completed {
    e: Loose,
    f: Loose,
    g: Loose,
    h: Loose,
}

impl Completed {
    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn coordinates_to(&self, x: &mut FeAsm, y: &mut FeAsm, z: &mut FeAsm) {
        self.e.mul_to(&self.f, x);
        self.g.mul_to(&self.h, y);
        self.f.mul_to(&self.g, z);
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn projective(&self) -> Projective {
        Projective {
            x: self.e.mul(&self.f),
            y: self.g.mul(&self.h),
            z: self.f.mul(&self.g),
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn extended(&self) -> Extended {
        let Projective { x, y, z } = self.projective();
        Extended {
            x,
            y,
            z,
            t: self.e.mul(&self.h),
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn twisted_projective(&self) -> TwistedProjective {
        TwistedProjective {
            x: self.e.mul(&self.f),
            y: self.g.mul(&self.h),
            z: self.f.mul(&self.g),
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn twisted_extended(&self) -> TwistedExtended {
        let TwistedProjective { x, y, z } = self.twisted_projective();
        TwistedExtended {
            x,
            y,
            z,
            t: self.e.mul(&self.h),
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn twisted_extended_to(&self, out: &mut TwistedExtended) {
        self.coordinates_to(&mut out.x, &mut out.y, &mut out.z);
        self.e.mul_to(&self.h, &mut out.t);
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn twisted_cached(&self) -> TwistedCached {
        let TwistedProjective { x, y, z } = self.twisted_projective();
        TwistedCached::from_coordinates(&x, &y, &z, &self.e.mul(&self.h))
    }
}

#[derive(Clone, Copy)]
struct TwistedProjective {
    x: FeAsm,
    y: FeAsm,
    z: FeAsm,
}

impl TwistedProjective {
    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn double_factors(&self) -> Completed {
        let a = self.x.square();
        let b = self.y.square();
        let z2 = self.z.square();
        Completed {
            e: self.x.add(&self.y).square().sub2(&a, &b),
            f: z2.double_add_sub(&a, &b),
            g: b.sub(&a),
            h: a.add(&b),
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn double(&mut self) {
        self.double_factors()
            .coordinates_to(&mut self.x, &mut self.y, &mut self.z);
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn double_to_extended(&self) -> TwistedExtended {
        self.double_factors().twisted_extended()
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn double_n_to_extended(&mut self, n: usize) -> TwistedExtended {
        for _ in 1..n {
            self.double();
        }
        self.double_to_extended()
    }
}

impl Zeroize for TwistedProjective {
    fn zeroize(&mut self) {
        self.x.0.zeroize();
        self.y.0.zeroize();
        self.z.0.zeroize();
    }
}

#[derive(Clone, Copy)]
pub(crate) struct TwistedExtended {
    x: FeAsm,
    y: FeAsm,
    z: FeAsm,
    t: FeAsm,
}

impl TwistedExtended {
    const IDENTITY: Self = Self {
        x: FeAsm::ZERO,
        y: FeAsm::ONE,
        z: FeAsm::ONE,
        t: FeAsm::ZERO,
    };

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn from_niels(niels: &TwistedAffineNiels) -> Self {
        // `y_plus_x - y_minus_x = 2*x`, `y_plus_x + y_minus_x = 2*y`.
        // Setting `(X, Y, Z, T) = (4*x, 4*y, 4, 4*x*y)` uses one multiplication.
        let two_x = niels.y_plus_x.sub(&niels.y_minus_x);
        let two_y = niels.y_plus_x.add(&niels.y_minus_x);
        let t = two_x.mul(&two_y);
        // Doubling the sum and difference stays below 8*B per limb.
        let x = Loose(two_x.0.map(|limb| limb << 1)).weak_reduce();
        let y = Loose(two_y.0.map(|limb| limb << 1)).weak_reduce();
        Self {
            x,
            y,
            z: FeAsm::from_u64(4),
            t,
        }
    }

    #[inline]
    fn projective(&self) -> TwistedProjective {
        TwistedProjective {
            x: self.x,
            y: self.y,
            z: self.z,
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn cached(&self) -> TwistedCached {
        TwistedCached::from_coordinates(&self.x, &self.y, &self.z, &self.t)
    }

    /// Mixed HWCD twisted `a = -1` addition (6M to projective, 7M to extended).
    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn add_niels_factors(&self, rhs: &TwistedAffineNiels) -> Completed {
        let a = self.y.sub(&self.x).mul(&rhs.y_minus_x.loose());
        let b = self.y.add(&self.x).mul(&rhs.y_plus_x.loose());
        let c = self.t.mul(&rhs.k2_xy);
        Completed {
            e: b.sub(&a),
            f: self.z.double_add(&c),
            g: self.z.double_sub(&c),
            h: b.add(&a),
        }
    }

    /// Full HWCD twisted `a = -1` addition (7M to projective, 8M to extended).
    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn add_cached_factors(&self, rhs: &TwistedCached) -> Completed {
        let a = self.y.sub(&self.x).mul(&rhs.y_minus_x.loose());
        let b = self.y.add(&self.x).mul(&rhs.y_plus_x.loose());
        let c = self.t.mul(&rhs.k2_t);
        let d = self.z.mul(&rhs.z2);
        Completed {
            e: b.sub(&a),
            f: d.add(&c),
            g: d.sub(&c),
            h: b.add(&a),
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn add_cached(&self, rhs: &TwistedCached) -> Self {
        self.add_cached_factors(rhs).twisted_extended()
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn add(&self, rhs: &Self) -> Self {
        self.add_cached(&rhs.cached())
    }

    /// Dual 4-isogeny `E_{-1, -44876}[n] -> E_{1, -44875}[n]`, pole-free on `E'[n]`.
    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn iso_to_untwisted(&self) -> Extended {
        let a = self.x.square();
        let b = self.y.square();
        let z2 = self.z.square();
        let e = self.t.mul(&self.z).double();
        let b_minus_a = b.sub(&a);
        let d1 = b.add(&a);
        let d2 = z2.double_add_sub(&a, &b);
        Extended {
            x: e.mul(&d2),
            y: b_minus_a.mul(&d1),
            z: d1.mul(&d2),
            t: e.mul(&b_minus_a),
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    pub(crate) fn montgomery_u(&self) -> [u8; 52] {
        // The Montgomery coordinate is (Y'/X')². Compute just the two
        // coordinates from the dual isogeny needed by this ratio.
        let a = self.x.square();
        let b = self.y.square();
        let z2 = self.z.square();
        let e = self.t.mul(&self.z).double();
        let x = e.mul(&z2.double_add_sub(&a, &b));
        let y = b.sub(&a).mul(&b.add(&a));
        y.mul(&x.invert()).square().to_bytes()
    }
}

impl Zeroize for TwistedExtended {
    fn zeroize(&mut self) {
        self.x.0.zeroize();
        self.y.0.zeroize();
        self.z.0.zeroize();
        self.t.0.zeroize();
    }
}

#[derive(Clone, Copy)]
#[repr(C, align(64))]
struct Cached {
    x: FeAsm,
    y: FeAsm,
    z: FeAsm,
    k_t: FeAsm,
}

impl Cached {
    const IDENTITY: Self = Self {
        x: FeAsm::ZERO,
        y: FeAsm::ONE,
        z: FeAsm::ONE,
        k_t: FeAsm::ZERO,
    };

    #[inline]
    fn projective(&self) -> Projective {
        Projective {
            x: self.x,
            y: self.y,
            z: self.z,
        }
    }

    #[inline]
    fn conditional_negate(&mut self, choice: u64) {
        self.x.conditional_negate(choice);
        self.k_t.conditional_negate(choice);
    }

    #[target_feature(enable = "bmi2,adx,avx2")]
    #[inline]
    fn select(table: &[Self; WINDOW_BUCKETS], digit: i8) -> Self {
        use core::arch::x86_64::{
            __m256i, _mm256_and_si256, _mm256_load_si256, _mm256_or_si256, _mm256_set1_epi64x,
            _mm256_setzero_si256, _mm256_store_si256,
        };
        const _: () = {
            assert!(core::mem::size_of::<Cached>() == 8 * 32);
            assert!(core::mem::align_of::<Cached>() >= 32);
        };
        let digit = digit as u8;
        let sign = digit >> 7;
        let magnitude = (digit ^ 0u8.wrapping_sub(sign)).wrapping_add(sign);
        // SAFETY: `bmi2,adx,avx2` target features are active, and `Cached` is 256 bytes
        // aligned to 64 bytes. At most one entry matches `magnitude in 1..=16`.
        #[allow(unsafe_code)]
        let mut selected = unsafe {
            let mut acc = [_mm256_setzero_si256(); 8];
            for (i, entry) in table.iter().enumerate() {
                let eq = u64::from(magnitude.ct_eq(&((i + 1) as u8)).unwrap_u8());
                let mask = core::hint::black_box(eq.wrapping_neg());
                let vmask = _mm256_set1_epi64x(mask as i64);
                let ptr = (entry as *const Self).cast::<__m256i>();
                let mut j = 0;
                while j < 8 {
                    acc[j] = _mm256_or_si256(
                        acc[j],
                        _mm256_and_si256(vmask, _mm256_load_si256(ptr.add(j))),
                    );
                    j += 1;
                }
            }
            let mut out = core::mem::MaybeUninit::<Self>::uninit();
            let dst = out.as_mut_ptr().cast::<__m256i>();
            let mut j = 0;
            while j < 8 {
                _mm256_store_si256(dst.add(j), acc[j]);
                j += 1;
            }
            out.assume_init()
        };
        let is_zero = core::hint::black_box(u64::from(magnitude.ct_eq(&0).unwrap_u8()));
        selected.y.0[0] |= is_zero;
        selected.z.0[0] |= is_zero;
        selected.conditional_negate(u64::from(sign));
        selected
    }
}

impl Zeroize for Cached {
    fn zeroize(&mut self) {
        self.x.0.zeroize();
        self.y.0.zeroize();
        self.z.0.zeroize();
        self.k_t.0.zeroize();
    }
}

#[derive(Clone, Copy)]
#[repr(C, align(64))]
struct TwistedCached {
    y_plus_x: FeAsm,
    y_minus_x: FeAsm,
    z2: FeAsm,
    k2_t: FeAsm,
}

impl TwistedCached {
    const IDENTITY: Self = Self {
        y_plus_x: FeAsm::ONE,
        y_minus_x: FeAsm::ONE,
        z2: FeAsm([2, 0, 0, 0, 0, 0, 0, 0]),
        k2_t: FeAsm::ZERO,
    };

    #[target_feature(enable = "bmi2,adx")]
    #[inline]
    fn from_coordinates(x: &FeAsm, y: &FeAsm, z: &FeAsm, t: &FeAsm) -> Self {
        Self {
            y_plus_x: y.add(x).weak_reduce(),
            y_minus_x: y.sub(x).weak_reduce(),
            z2: z.double().weak_reduce(),
            k2_t: t.double().mul_small(MINUS_D_TWISTED),
        }
    }

    #[inline]
    fn projective(&self) -> TwistedProjective {
        // `(y_plus_x - y_minus_x, y_plus_x + y_minus_x, z2) = (2*X, 2*Y, 2*Z)`.
        TwistedProjective {
            x: self.y_plus_x.sub(&self.y_minus_x).weak_reduce(),
            y: self.y_plus_x.add(&self.y_minus_x).weak_reduce(),
            z: self.z2,
        }
    }

    #[inline]
    fn conditional_negate(&mut self, choice: u64) {
        FeAsm::conditional_swap(&mut self.y_plus_x, &mut self.y_minus_x, choice);
        self.k2_t.conditional_negate(choice);
    }

    #[target_feature(enable = "bmi2,adx,avx2")]
    #[inline]
    fn select(table: &[Self; WINDOW_BUCKETS], digit: i8) -> Self {
        use core::arch::x86_64::{
            __m256i, _mm256_and_si256, _mm256_load_si256, _mm256_or_si256, _mm256_set1_epi64x,
            _mm256_setzero_si256, _mm256_store_si256,
        };
        const _: () = {
            assert!(core::mem::size_of::<TwistedCached>() == 8 * 32);
            assert!(core::mem::align_of::<TwistedCached>() >= 32);
        };
        let digit = digit as u8;
        let sign = digit >> 7;
        let magnitude = (digit ^ 0u8.wrapping_sub(sign)).wrapping_add(sign);
        // SAFETY: `bmi2,adx,avx2` target features are active, and `TwistedCached` is
        // 256 bytes aligned to 64 bytes. At most one entry matches `magnitude in 1..=16`.
        #[allow(unsafe_code)]
        let mut selected = unsafe {
            let mut acc = [_mm256_setzero_si256(); 8];
            for (i, entry) in table.iter().enumerate() {
                let eq = u64::from(magnitude.ct_eq(&((i + 1) as u8)).unwrap_u8());
                let mask = core::hint::black_box(eq.wrapping_neg());
                let vmask = _mm256_set1_epi64x(mask as i64);
                let ptr = (entry as *const Self).cast::<__m256i>();
                let mut j = 0;
                while j < 8 {
                    acc[j] = _mm256_or_si256(
                        acc[j],
                        _mm256_and_si256(vmask, _mm256_load_si256(ptr.add(j))),
                    );
                    j += 1;
                }
            }
            let mut out = core::mem::MaybeUninit::<Self>::uninit();
            let dst = out.as_mut_ptr().cast::<__m256i>();
            let mut j = 0;
            while j < 8 {
                _mm256_store_si256(dst.add(j), acc[j]);
                j += 1;
            }
            out.assume_init()
        };
        let is_zero = core::hint::black_box(u64::from(magnitude.ct_eq(&0).unwrap_u8()));
        selected.y_plus_x.0[0] |= is_zero;
        selected.y_minus_x.0[0] |= is_zero;
        selected.z2.0[0] |= is_zero << 1;
        selected.conditional_negate(u64::from(sign));
        selected
    }
}

impl Zeroize for TwistedCached {
    fn zeroize(&mut self) {
        self.y_plus_x.0.zeroize();
        self.y_minus_x.0.zeroize();
        self.z2.0.zeroize();
        self.k2_t.0.zeroize();
    }
}

#[inline]
fn comb_digit(bytes: &[u8; 52], row: usize, comb: usize) -> (u8, u64) {
    // Bit i+1 gives the sign of digit i. The leading positive digit
    // uses the forced bit 420, above the scalar bytes.
    let top = row + 84 * comb + 71;
    let top_bit = if top < 416 {
        (bytes[top >> 3] >> (top & 7)) & 1
    } else {
        (top == 420) as u8
    };
    let sign = top_bit ^ 1;
    let mut digit = 0;
    for tooth in 0..5 {
        let bit = row + 84 * comb + 14 * tooth + 1;
        digit |= (((bytes[bit >> 3] >> (bit & 7)) & 1) ^ sign) << tooth;
    }
    (digit, u64::from(sign))
}

#[target_feature(enable = "bmi2,adx,avx2")]
#[inline]
fn comb_multiple(bytes: &[u8; 52], row: usize, comb: usize) -> TwistedAffineNiels {
    let (digit, sign) = comb_digit(bytes, row, comb);
    let mut multiple = TwistedAffineNiels::select(&BASEPOINT_COMB[comb], digit);
    multiple.conditional_negate(sign);
    multiple
}

#[target_feature(enable = "bmi2,adx,avx2")]
pub(crate) fn mul_base_twisted(bytes: &[u8; 52]) -> TwistedExtended {
    // Compute `[k]G'` on the 4-isogenous twisted curve `E_{-1, -44876}` using 6M/7M
    // HWCD mixed addition.
    let first = comb_multiple(bytes, COMB_ROWS - 1, 0);
    let mut acc = Zeroizing::new(TwistedExtended::from_niels(&first));
    for row in (0..COMB_ROWS).rev() {
        let start = if row == COMB_ROWS - 1 { 1 } else { 0 };
        for comb in start..BASEPOINT_COMB.len() {
            let multiple = comb_multiple(bytes, row, comb);
            let sum = acc.add_niels_factors(&multiple);
            if comb == 4 && row != 0 {
                sum.twisted_projective()
                    .double_factors()
                    .twisted_extended_to(&mut acc);
            } else {
                sum.twisted_extended_to(&mut acc);
            }
        }
    }

    // Forcing the low bit to one represented k + 1 when k was even.
    let mut negative = BASEPOINT_ODD[0];
    negative.conditional_negate(1);
    let even = u64::from((bytes[0] & 1) ^ 1);
    let correction =
        TwistedAffineNiels::conditional_select(&TwistedAffineNiels::IDENTITY, &negative, even);
    acc.add_niels_factors(&correction).twisted_extended()
}

#[target_feature(enable = "bmi2,adx,avx2")]
pub(crate) fn mul_base(bytes: &[u8; 52]) -> Extended {
    mul_base_twisted(bytes).iso_to_untwisted()
}

#[target_feature(enable = "bmi2,adx,avx2")]
pub(crate) fn mul_base_bytes(scalar: &[u8; 52]) -> EdwardsPoint {
    mul_base(scalar).to_public()
}

#[inline]
fn unsigned_window(bytes: &[u8; 52], bit: usize, width: usize) -> u8 {
    let byte = (bit >> 3).min(50);
    let word = u32::from(bytes[byte]) | (u32::from(bytes[byte + 1]) << 8);
    ((word >> (bit - 8 * byte)) & ((1 << width) - 1)) as u8
}

#[inline]
fn signed_digit(bytes: &[u8; 52], bit: usize) -> i8 {
    signed_digit_width(bytes, bit, WINDOW_WIDTH)
}

#[inline]
fn signed_digit_width(bytes: &[u8; 52], bit: usize, width: usize) -> i8 {
    let window = unsigned_window(bytes, bit, width);
    let previous_sign = unsigned_window(bytes, bit.saturating_sub(1), 1) & u8::from(bit != 0);
    // The sign bit subtracted from this window is carried into the next.
    let sign = window >> (width - 1);
    window
        .wrapping_add(previous_sign)
        .wrapping_sub(sign << width) as i8
}

/// Constant-time scalar multiplication on arbitrary cofactor-4 `EdwardsPoint`s.
#[target_feature(enable = "bmi2,adx,avx2")]
pub(crate) fn mul_scalar_bytes(point: &EdwardsPoint, scalar: &[u8; 52]) -> EdwardsPoint {
    let point = Zeroizing::new(Extended::from_public(point));
    let base = Zeroizing::new(point.cached());
    let mut table = Zeroizing::new([Cached::IDENTITY; WINDOW_BUCKETS]);
    table[0] = *base;
    let mut multiple = Zeroizing::new(point.projective().double_to_extended());
    table[1] = multiple.cached();
    for entry in &mut table[2..] {
        *multiple = multiple.add_cached(&base);
        *entry = multiple.cached();
    }

    let high = Cached::select(
        &table,
        signed_digit(scalar, (SCALAR_WINDOWS - 1) * WINDOW_WIDTH),
    );
    let mut acc = Zeroizing::new(high.projective());
    for window in (1..SCALAR_WINDOWS - 1).rev() {
        let multiple = Cached::select(&table, signed_digit(scalar, window * WINDOW_WIDTH));
        let sum = acc
            .double_n_to_extended(WINDOW_WIDTH)
            .add_cached_factors(&multiple);
        let Projective { x, y, z } = &mut *acc;
        sum.coordinates_to(x, y, z);
    }
    let low = Cached::select(&table, signed_digit(scalar, 0));
    acc.double_n_to_extended(WINDOW_WIDTH)
        .add_cached(&low)
        .to_public()
}

/// Constant-time prime-order / Decaf scalar multiplication via `E_{-1, -44876}[n]`.
///
/// Clears 4-torsion via `iso_to_twisted`, multiplies by `scalar * 4^-1 mod n`
/// using 7M HWCD twisted addition, and maps back to `E_{1, -44875}[n]`.
#[target_feature(enable = "bmi2,adx,avx2")]
pub(crate) fn solidus_mul_scalar_bytes(point: &EdwardsPoint, scalar: &[u8; 52]) -> EdwardsPoint {
    let table = solidus_scalar_table(point);
    solidus_mul_with_table(&table, scalar)
}

#[target_feature(enable = "bmi2,adx,avx2")]
#[inline]
fn solidus_scalar_table(point: &EdwardsPoint) -> Zeroizing<[TwistedCached; WINDOW_BUCKETS]> {
    let point = Zeroizing::new(Extended::from_public(point).iso_to_twisted());
    let base = Zeroizing::new(point.cached());
    let mut table = Zeroizing::new([TwistedCached::IDENTITY; WINDOW_BUCKETS]);
    table[0] = *base;
    let mut multiple = Zeroizing::new(point.projective().double_to_extended());
    table[1] = multiple.cached();
    for entry in &mut table[2..] {
        multiple
            .add_cached_factors(&base)
            .twisted_extended_to(&mut multiple);
        *entry = multiple.cached();
    }
    table
}

#[target_feature(enable = "bmi2,adx,avx2")]
#[inline]
fn solidus_mul_with_table(
    table: &[TwistedCached; WINDOW_BUCKETS],
    scalar: &[u8; 52],
) -> EdwardsPoint {
    let scaled = Zeroizing::new(div4_mod_n(scalar));
    let high = TwistedCached::select(
        table,
        signed_digit(&scaled, (SCALAR_WINDOWS - 1) * WINDOW_WIDTH),
    );
    let mut acc = Zeroizing::new(high.projective());
    for window in (1..SCALAR_WINDOWS - 1).rev() {
        let multiple = TwistedCached::select(table, signed_digit(&scaled, window * WINDOW_WIDTH));
        let sum = acc
            .double_n_to_extended(WINDOW_WIDTH)
            .add_cached_factors(&multiple);
        let TwistedProjective { x, y, z } = &mut *acc;
        sum.coordinates_to(x, y, z);
    }
    let low = TwistedCached::select(table, signed_digit(&scaled, 0));
    acc.double_n_to_extended(WINDOW_WIDTH)
        .add_cached(&low)
        .iso_to_untwisted()
        .to_public()
}

// Width-w non-adjacent form of the scalar integer, including one carry bit.
fn wnaf(bytes: &[u8; 52], width: usize) -> ([i8; WNAF_BITS], usize) {
    let mut digits = [0; WNAF_BITS];
    let mut len = 0;
    let mut carry = 0u16;
    let mut bit = 0;
    while bit < WNAF_BITS {
        let window = u16::from(unsigned_window(bytes, bit, width)) + carry;
        if window & 1 == 0 {
            bit += 1;
        } else {
            carry = window >> (width - 1);
            digits[bit] = (window as i16 - ((carry as i16) << width)) as i8;
            len = bit + 1;
            bit += width;
        }
    }
    (digits, len)
}

#[target_feature(enable = "bmi2,adx")]
fn odd_multiples(point: &EdwardsPoint) -> [Cached; 8] {
    let mut multiple = Extended::from_public(point);
    let step = multiple.projective().double_to_extended().cached();
    let mut odd = [multiple.cached(); 8];
    for entry in &mut odd[1..] {
        multiple = multiple.add_cached(&step);
        *entry = multiple.cached();
    }
    odd
}

#[target_feature(enable = "bmi2,adx")]
fn twisted_odd_multiples(point: &TwistedExtended) -> [TwistedCached; 8] {
    let mut multiple = *point;
    let step = multiple.projective().double_to_extended().cached();
    let mut odd = [multiple.cached(); 8];
    for entry in &mut odd[1..] {
        multiple = multiple.add_cached(&step);
        *entry = multiple.cached();
    }
    odd
}

#[target_feature(enable = "bmi2,adx")]
#[inline]
fn add_cached_odd(odd: &[Cached; 8], acc: &Extended, digit: i8) -> Completed {
    let index = usize::from(digit.unsigned_abs() >> 1);
    let negative = u64::from(digit < 0);
    let mut multiple = odd[index];
    multiple.conditional_negate(negative);
    acc.add_cached_factors(&multiple)
}

#[target_feature(enable = "bmi2,adx")]
fn straus_untwisted(
    a: &[u8; 52],
    p: &EdwardsPoint,
    b: &[u8; 52],
    q: Option<&EdwardsPoint>,
) -> Extended {
    let (a_digits, a_len) = wnaf(a, 5);
    let (b_digits, b_len) = if q.is_some() {
        wnaf(b, 5)
    } else {
        ([0; WNAF_BITS], 0)
    };
    let len = a_len.max(b_len);
    if len == 0 {
        return Extended::IDENTITY;
    }
    let a_odd = odd_multiples(p);
    let b_odd = q.map(|point| odd_multiples(point));
    let mut acc = Extended::IDENTITY;
    let mut bit = len - 1;
    // Skip T across the zero digits between additions.
    while bit != 0 {
        let a_digit = a_digits[bit];
        let b_digit = b_digits[bit];
        let sum = if let (Some(b_odd), true) = (&b_odd, b_digit != 0) {
            if a_digit != 0 {
                acc = add_cached_odd(&a_odd, &acc, a_digit).extended();
            }
            add_cached_odd(b_odd, &acc, b_digit)
        } else {
            add_cached_odd(&a_odd, &acc, a_digit)
        };
        let mut projective = sum.projective();
        bit -= 1;
        while bit != 0 && a_digits[bit] == 0 && b_digits[bit] == 0 {
            projective.double();
            bit -= 1;
        }
        acc = projective.double_to_extended();
    }

    if a_digits[0] != 0 {
        acc = add_cached_odd(&a_odd, &acc, a_digits[0]).extended();
    }
    if let (Some(b_odd), true) = (&b_odd, b_digits[0] != 0) {
        acc = add_cached_odd(b_odd, &acc, b_digits[0]).extended();
    }
    acc
}

enum TwistedOddTable<'a> {
    Cached(&'a [TwistedCached; 8]),
    Basepoint,
}

impl TwistedOddTable<'_> {
    #[target_feature(enable = "bmi2,adx,avx2")]
    #[inline]
    fn add_factors(&self, acc: &TwistedExtended, digit: i8) -> Completed {
        let index = usize::from(digit.unsigned_abs() >> 1);
        let negative = u64::from(digit < 0);
        match self {
            Self::Cached(odd) => {
                let mut multiple = odd[index];
                multiple.conditional_negate(negative);
                acc.add_cached_factors(&multiple)
            }
            Self::Basepoint => {
                let mut multiple = BASEPOINT_ODD[index];
                multiple.conditional_negate(negative);
                acc.add_niels_factors(&multiple)
            }
        }
    }
}

#[target_feature(enable = "bmi2,adx,avx2")]
fn straus_twisted(
    a: &[u8; 52],
    p: &EdwardsPoint,
    b: &[u8; 52],
    q: Option<&EdwardsPoint>,
) -> Extended {
    let a_scaled = div4_mod_n(a);
    let b_scaled = q.map(|_| div4_mod_n(b));
    let (a_digits, a_len) = wnaf(&a_scaled, 5);
    let (b_digits, b_len) = match &b_scaled {
        Some(bs) => wnaf(bs, 5),
        None => wnaf(b, 8),
    };
    let len = a_len.max(b_len);
    if len == 0 {
        return Extended::IDENTITY;
    }
    let p_twisted = Extended::from_public(p).iso_to_twisted();
    let a_odd = twisted_odd_multiples(&p_twisted);
    let b_odd = q.map(|point| {
        let q_twisted = Extended::from_public(point).iso_to_twisted();
        twisted_odd_multiples(&q_twisted)
    });
    let a_table = TwistedOddTable::Cached(&a_odd);
    let b_table = b_odd
        .as_ref()
        .map_or(TwistedOddTable::Basepoint, TwistedOddTable::Cached);
    let mut acc = TwistedExtended::IDENTITY;
    let mut bit = len - 1;
    while bit != 0 {
        let a_digit = a_digits[bit];
        let b_digit = b_digits[bit];
        let sum = if b_digit != 0 {
            if a_digit != 0 {
                acc = a_table.add_factors(&acc, a_digit).twisted_extended();
            }
            b_table.add_factors(&acc, b_digit)
        } else {
            a_table.add_factors(&acc, a_digit)
        };
        let mut projective = sum.twisted_projective();
        bit -= 1;
        while bit != 0 && a_digits[bit] == 0 && b_digits[bit] == 0 {
            projective.double();
            bit -= 1;
        }
        acc = projective.double_to_extended();
    }

    if a_digits[0] != 0 {
        acc = a_table.add_factors(&acc, a_digits[0]).twisted_extended();
    }
    if b_digits[0] != 0 {
        acc = b_table.add_factors(&acc, b_digits[0]).twisted_extended();
    }
    acc.iso_to_untwisted()
}

#[target_feature(enable = "bmi2,adx,avx2")]
pub(crate) fn vartime_double_scalar_mul_basepoint_bytes(
    a: &[u8; 52],
    a_point: &EdwardsPoint,
    b: &[u8; 52],
) -> EdwardsPoint {
    // Preserve arbitrary cofactor-4 torsion on `a_point`.
    straus_untwisted(a, a_point, &[0; 52], None)
        .add(&mul_base(b))
        .to_public()
}

#[target_feature(enable = "bmi2,adx")]
pub(crate) fn vartime_double_scalar_mul_bytes(
    a: &[u8; 52],
    p: &EdwardsPoint,
    b: &[u8; 52],
    q: &EdwardsPoint,
) -> EdwardsPoint {
    straus_untwisted(a, p, b, Some(q)).to_public()
}

#[target_feature(enable = "bmi2,adx,avx2")]
pub(crate) fn solidus_vartime_double_scalar_mul_basepoint_bytes(
    a: &[u8; 52],
    a_point: &EdwardsPoint,
    b: &[u8; 52],
) -> EdwardsPoint {
    straus_twisted(a, a_point, b, None).to_public()
}

const MSM_CHUNK_SIZE: usize = 64;
const MSM_WINDOWS: usize = WNAF_BITS.div_ceil(WINDOW_WIDTH);

pub(crate) struct PippengerState {
    sums: [Option<Extended>; MSM_WINDOWS],
}

impl PippengerState {
    pub(crate) const fn new() -> Self {
        Self {
            sums: [None; MSM_WINDOWS],
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    pub(crate) fn add_chunk_bytes(&mut self, scalars: &[[u8; 52]], points: &[EdwardsPoint]) {
        assert_eq!(scalars.len(), points.len());
        let mut cached = [Cached::IDENTITY; MSM_CHUNK_SIZE];
        for (scalars, points) in scalars
            .chunks(MSM_CHUNK_SIZE)
            .zip(points.chunks(MSM_CHUNK_SIZE))
        {
            for (entry, point) in cached.iter_mut().zip(points) {
                *entry = Extended::from_public(point).cached();
            }
            for (window, sum) in self.sums.iter_mut().enumerate() {
                if let Some(chunk_sum) =
                    pippenger_window(scalars, points, &cached, window * WINDOW_WIDTH)
                {
                    *sum = Some(match sum {
                        Some(previous) => previous.add(&chunk_sum),
                        None => chunk_sum,
                    });
                }
            }
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    pub(crate) fn finish(&self) -> EdwardsPoint {
        let Some((top, leading)) = self
            .sums
            .iter()
            .enumerate()
            .rev()
            .find_map(|(i, sum)| sum.as_ref().map(|point| (i, point)))
        else {
            return EdwardsPoint::IDENTITY;
        };
        if top == 0 {
            return leading.to_public();
        }
        let mut acc = leading.projective();
        // Only the final window needs extended coordinates in the result.
        for sum in self.sums[1..top].iter().rev() {
            acc = if let Some(sum) = sum {
                acc.double_n_to_extended(WINDOW_WIDTH)
                    .add_cached_factors(&sum.cached())
                    .projective()
            } else {
                for _ in 0..WINDOW_WIDTH {
                    acc.double();
                }
                acc
            };
        }
        let acc = acc.double_n_to_extended(WINDOW_WIDTH);
        match &self.sums[0] {
            Some(sum) => acc.add(sum).to_public(),
            None => acc.to_public(),
        }
    }
}

#[target_feature(enable = "bmi2,adx")]
fn pippenger_window(
    scalars: &[[u8; 52]],
    points: &[EdwardsPoint],
    cached: &[Cached],
    bit: usize,
) -> Option<Extended> {
    let mut buckets = [None; WINDOW_BUCKETS];
    for ((scalar, point), entry) in scalars.iter().zip(points).zip(cached) {
        let digit = signed_digit(scalar, bit);
        if digit != 0 {
            let negative = u64::from(digit < 0);
            let bucket: &mut Option<Extended> = &mut buckets[usize::from(digit.unsigned_abs()) - 1];
            *bucket = Some(match bucket {
                Some(sum) => {
                    let mut entry = *entry;
                    entry.conditional_negate(negative);
                    sum.add_cached(&entry)
                }
                None => {
                    let mut point = Extended::from_public(point);
                    point.x.conditional_negate(negative);
                    point.t.conditional_negate(negative);
                    point
                }
            });
        }
    }

    let high = buckets.iter().rposition(Option::is_some)?;
    let mut running = buckets[high].unwrap_or(Extended::IDENTITY);
    let mut sum = running;
    for bucket in buckets[..high].iter().rev() {
        if let Some(bucket) = bucket {
            running = running.add(bucket);
        }
        sum = sum.add(&running);
    }
    Some(sum)
}

#[target_feature(enable = "bmi2,adx")]
pub(crate) fn vartime_multiscalar_mul_bytes(
    scalars: &[[u8; 52]],
    points: &[EdwardsPoint],
) -> Option<EdwardsPoint> {
    if scalars.len() != points.len() {
        return None;
    }
    Some(match (scalars, points) {
        ([], []) => EdwardsPoint::IDENTITY,
        ([scalar], [point]) => straus_untwisted(scalar, point, &[0; 52], None).to_public(),
        ([a, b], [p, q]) => vartime_double_scalar_mul_bytes(a, p, b, q),
        _ => {
            let mut state = PippengerState::new();
            state.add_chunk_bytes(scalars, points);
            state.finish()
        }
    })
}

pub(crate) struct SolidusPippengerState {
    width: usize,
    sums: [Option<TwistedExtended>; (SCALAR_BITS + 1).div_ceil(4)],
}

impl SolidusPippengerState {
    pub(crate) const fn new() -> Self {
        Self::with_width(WINDOW_WIDTH)
    }

    const fn with_width(width: usize) -> Self {
        Self {
            width,
            sums: [None; (SCALAR_BITS + 1).div_ceil(4)],
        }
    }

    #[target_feature(enable = "bmi2,adx,avx2")]
    pub(crate) fn add_chunk_bytes(&mut self, scalars: &[[u8; 52]], points: &[EdwardsPoint]) {
        assert_eq!(scalars.len(), points.len());
        let mut scaled_scalars = [[0u8; 52]; MSM_CHUNK_SIZE];
        let mut twisted_points = [TwistedExtended::IDENTITY; MSM_CHUNK_SIZE];
        let mut niels = [TwistedAffineNiels::IDENTITY; MSM_CHUNK_SIZE];
        let width = self.width;
        let windows = (SCALAR_BITS + 1).div_ceil(width);
        for (scalars, points) in scalars
            .chunks(MSM_CHUNK_SIZE)
            .zip(points.chunks(MSM_CHUNK_SIZE))
        {
            let len = scalars.len();
            for i in 0..len {
                scaled_scalars[i] = div4_mod_n(&scalars[i]);
                twisted_points[i] = Extended::from_public(&points[i]).iso_to_twisted();
            }
            twisted_batch_normalize(&mut twisted_points[..len], &mut niels[..len]);
            for (window, sum) in self.sums[..windows].iter_mut().enumerate() {
                if let Some(chunk_sum) = twisted_pippenger_window(
                    &scaled_scalars[..len],
                    &twisted_points[..len],
                    &niels[..len],
                    window * width,
                    width,
                ) {
                    *sum = Some(match sum {
                        Some(previous) => previous.add(&chunk_sum),
                        None => chunk_sum,
                    });
                }
            }
        }
    }

    #[target_feature(enable = "bmi2,adx")]
    pub(crate) fn finish(&self) -> EdwardsPoint {
        let Some((top, leading)) = self
            .sums
            .iter()
            .enumerate()
            .rev()
            .find_map(|(i, sum)| sum.as_ref().map(|point| (i, point)))
        else {
            return EdwardsPoint::IDENTITY;
        };
        if top == 0 {
            return leading.iso_to_untwisted().to_public();
        }
        let mut acc = leading.projective();
        for sum in self.sums[1..top].iter().rev() {
            acc = if let Some(sum) = sum {
                acc.double_n_to_extended(self.width)
                    .add_cached_factors(&sum.cached())
                    .twisted_projective()
            } else {
                for _ in 0..self.width {
                    acc.double();
                }
                acc
            };
        }
        let acc = acc.double_n_to_extended(self.width);
        match &self.sums[0] {
            Some(sum) => acc.add(sum).iso_to_untwisted().to_public(),
            None => acc.iso_to_untwisted().to_public(),
        }
    }
}

#[target_feature(enable = "bmi2,adx")]
fn twisted_batch_normalize(points: &mut [TwistedExtended], niels: &mut [TwistedAffineNiels]) {
    let mut products = [FeAsm::ONE; MSM_CHUNK_SIZE];
    let mut product = FeAsm::ONE;
    for (point, prefix) in points.iter_mut().zip(&mut products) {
        // Treat an exceptional Z = 0 as the identity before multiplying.
        if point.z.is_zero() == 1 {
            *point = TwistedExtended::IDENTITY;
        }
        *prefix = product;
        product = product.mul(&point.z);
    }

    let mut inverse = product.invert();
    let prefixes = &products[..points.len()];
    for ((point, entry), prefix) in points.iter_mut().zip(niels).zip(prefixes).rev() {
        let inv_z = inverse.mul(prefix);
        inverse = inverse.mul(&point.z);
        point.x = point.x.mul(&inv_z);
        point.y = point.y.mul(&inv_z);
        point.t = point.t.mul(&inv_z);
        point.z = FeAsm::ONE;
        *entry = TwistedAffineNiels {
            y_plus_x: point.y.add(&point.x).weak_reduce(),
            y_minus_x: point.y.sub(&point.x).weak_reduce(),
            k2_xy: point.t.double().mul_small(MINUS_D_TWISTED),
        };
    }
}

#[target_feature(enable = "bmi2,adx,avx2")]
fn twisted_pippenger_window(
    scalars: &[[u8; 52]],
    points: &[TwistedExtended],
    niels: &[TwistedAffineNiels],
    bit: usize,
    width: usize,
) -> Option<TwistedExtended> {
    let mut buckets = [None; 32];
    for ((scalar, point), entry) in scalars.iter().zip(points).zip(niels) {
        let digit = signed_digit_width(scalar, bit, width);
        if digit != 0 {
            let negative = u64::from(digit < 0);
            let bucket: &mut Option<TwistedExtended> =
                &mut buckets[usize::from(digit.unsigned_abs()) - 1];
            *bucket = Some(match bucket {
                Some(sum) => {
                    let mut entry = *entry;
                    entry.conditional_negate(negative);
                    sum.add_niels_factors(&entry).twisted_extended()
                }
                None => {
                    let mut point = *point;
                    point.x.conditional_negate(negative);
                    point.t.conditional_negate(negative);
                    point
                }
            });
        }
    }

    let high = buckets.iter().rposition(Option::is_some)?;
    let mut sum = buckets[high].unwrap_or(TwistedExtended::IDENTITY);
    let mut running = sum.cached();
    for bucket in buckets[..high].iter().rev() {
        if let Some(bucket) = bucket {
            running = bucket.add_cached_factors(&running).twisted_cached();
        }
        sum = sum.add_cached(&running);
    }
    Some(sum)
}

#[target_feature(enable = "bmi2,adx,avx2")]
pub(crate) fn solidus_vartime_multiscalar_mul_bytes(
    scalars: &[[u8; 52]],
    points: &[EdwardsPoint],
) -> Option<EdwardsPoint> {
    if scalars.len() != points.len() {
        return None;
    }
    Some(match (scalars, points) {
        ([], []) => EdwardsPoint::IDENTITY,
        ([scalar], [point]) => straus_twisted(scalar, point, &[0; 52], None).to_public(),
        ([a, b], [p, q]) => straus_twisted(a, p, b, Some(q)).to_public(),
        _ => {
            let width = match scalars.len() {
                0..=48 => 4,
                49..=128 => 5,
                _ => 6,
            };
            let mut state = SolidusPippengerState::with_width(width);
            state.add_chunk_bytes(scalars, points);
            state.finish()
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ct_eq_edwards(a: &EdwardsPoint, b: &EdwardsPoint) -> bool {
        let a = Extended::from_public(a);
        let b = Extended::from_public(b);
        #[allow(unsafe_code)]
        unsafe {
            if a.z.is_zero() == 1 || b.z.is_zero() == 1 {
                return false;
            }
            let x1y2 = a.x.mul(&b.y);
            let y1x2 = a.y.mul(&b.x);
            let x1z2 = a.x.mul(&b.z);
            let z1x2 = a.z.mul(&b.x);
            let y1z2 = a.y.mul(&b.z);
            let z1y2 = a.z.mul(&b.y);
            (x1y2.ct_eq(&y1x2) & x1z2.ct_eq(&z1x2) & y1z2.ct_eq(&z1y2)) == 1
        }
    }

    #[test]
    fn twisted_isogeny_and_prime_order_ops_match_untwisted() {
        if crate::require_test_asm().is_none() {
            return;
        }
        let mut s1 = [0u8; 52];
        s1[0] = 1;
        let mut s4 = [0u8; 52];
        s4[0] = 4;
        let mut s_big = [0xa5u8; 52];
        s_big[51] = 0x9f; // > n (clamped-like)
        let mut s_canon = [0x37u8; 52];
        s_canon[51] = 0x1f; // < n

        #[allow(unsafe_code)]
        unsafe {
            let g = mul_base_bytes(&s1);
            let g4 = mul_base_bytes(&s4);
            let g_ext = Extended::from_public(&g);
            let roundtrip = g_ext.iso_to_twisted().iso_to_untwisted().to_public();
            assert!(ct_eq_edwards(&roundtrip, &g4));

            // Identity, self-addition, and inverse addition on twisted curve.
            let g_tw = g_ext.iso_to_twisted();
            let mut neg_g_tw = g_tw;
            neg_g_tw.x.conditional_negate(1);
            neg_g_tw.t.conditional_negate(1);
            let zero_tw = g_tw.add(&neg_g_tw).iso_to_untwisted().to_public();
            assert!(ct_eq_edwards(&zero_tw, &EdwardsPoint::IDENTITY));
            let dbl_via_add = g_tw.add(&g_tw).iso_to_untwisted().to_public();
            let dbl_via_dbl = g_tw
                .projective()
                .double_to_extended()
                .iso_to_untwisted()
                .to_public();
            assert!(ct_eq_edwards(&dbl_via_add, &dbl_via_dbl));

            // Twisted prime-order scalar mul matches untwisted for all canonical scalars `< n`,
            // and matches `mul_base_bytes` even for full 416-bit scalars `>= n`.
            let p = mul_base_bytes(&s_canon);
            for scalar in [&[0u8; 52], &s1, &s4, &s_canon] {
                let expected = mul_scalar_bytes(&p, scalar);
                let got = solidus_mul_scalar_bytes(&p, scalar);
                assert!(ct_eq_edwards(&got, &expected));
            }
            assert!(ct_eq_edwards(
                &solidus_mul_scalar_bytes(&g, &s_big),
                &mul_base_bytes(&s_big),
            ));

            // Double scalar mul basepoint and Pippenger match untwisted on prime-order points.
            let expected_dbl = vartime_double_scalar_mul_basepoint_bytes(&s_canon, &p, &s_canon);
            let got_dbl = solidus_vartime_double_scalar_mul_basepoint_bytes(&s_canon, &p, &s_canon);
            assert!(ct_eq_edwards(&got_dbl, &expected_dbl));

            let mut scalars = [[0u8; 52]; 5];
            let mut points = [EdwardsPoint::IDENTITY; 5];
            for i in 0..5 {
                scalars[i] = s_canon;
                scalars[i][0] ^= (i as u8 + 1) * 19;
                let mut ps = [0u8; 52];
                ps[0] = (i as u8) + 2;
                points[i] = mul_base_bytes(&ps);
            }
            let expected_msm = vartime_multiscalar_mul_bytes(&scalars, &points).unwrap();
            let got_msm = solidus_vartime_multiscalar_mul_bytes(&scalars, &points).unwrap();
            assert!(ct_eq_edwards(&got_msm, &expected_msm));

            let mut acc = SolidusPippengerState::new();
            acc.add_chunk_bytes(&scalars[..2], &points[..2]);
            acc.add_chunk_bytes(&scalars[2..], &points[2..]);
            assert!(ct_eq_edwards(&acc.finish(), &expected_msm));
        }
    }

    #[test]
    fn twisted_pippenger_window_thresholds() {
        let Some(backend) = crate::require_test_asm() else {
            return;
        };
        let mut one = [0; 52];
        one[0] = 1;
        let generator = backend.mul_base_bytes(&one);
        // The affine chunk normalization treats a zero projective Z as identity.
        let mut zero_z = [TwistedExtended {
            z: FeAsm::ZERO,
            ..TwistedExtended::IDENTITY
        }];
        let mut niels = [TwistedAffineNiels::IDENTITY];
        #[allow(unsafe_code)]
        // SAFETY: The backend token proves BMI2 and ADX support.
        unsafe {
            twisted_batch_normalize(&mut zero_z, &mut niels);
            let identity = TwistedAffineNiels::IDENTITY;
            assert_eq!(niels[0].y_plus_x.ct_eq(&identity.y_plus_x), 1);
            assert_eq!(niels[0].y_minus_x.ct_eq(&identity.y_minus_x), 1);
            assert_eq!(niels[0].k2_xy.ct_eq(&identity.k2_xy), 1);
        }

        let mut points = [generator; 129];
        points[127] = EdwardsPoint::IDENTITY;
        let mut scalars = [[0; 52]; 129];
        scalars[0] = [255; 52];
        for (i, scalar) in scalars.iter_mut().enumerate().skip(1) {
            scalar[0] = i as u8;
        }

        for len in [48, 49, 128, 129] {
            let sum: u16 = (1..len).filter(|&i| i != 127).map(|i| i as u16).sum();
            let mut correction = [0; 52];
            correction[..2].copy_from_slice(&sum.to_le_bytes());
            let expected = backend.solidus_vartime_double_scalar_mul_basepoint_bytes(
                &scalars[0],
                &generator,
                &correction,
            );
            let got = backend
                .solidus_vartime_multiscalar_mul_bytes(&scalars[..len], &points[..len])
                .unwrap();
            assert!(ct_eq_edwards(&got, &expected), "window for {len} points");
        }
    }
}

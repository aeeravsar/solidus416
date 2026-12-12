//! Limb arithmetic shared by the field and scalar moduli.

use subtle::{Choice, ConditionallySelectable};

#[inline(never)] // Keep the shared encoder visible to the constant-time audit.
pub(crate) fn encode(limbs: &[u64; 7]) -> [u8; 52] {
    let mut bytes = [0; 52];
    let mut i = 0;
    while i < 6 {
        let word = limbs[i].to_le_bytes();
        let mut j = 0;
        while j < 8 {
            bytes[8 * i + j] = word[j];
            j += 1;
        }
        i += 1;
    }
    let tail = (limbs[6] as u32).to_le_bytes();
    bytes[48] = tail[0];
    bytes[49] = tail[1];
    bytes[50] = tail[2];
    bytes[51] = tail[3];
    bytes
}

fn unpack<const N: usize, const WORDS: usize, const BYTES: usize>(bytes: &[u8; BYTES]) -> [u64; N] {
    let mut limbs = [0; N];
    let mut i = 0;
    while i < WORDS {
        let j = 8 * i;
        limbs[i] = u64::from_le_bytes([
            bytes[j],
            bytes[j + 1],
            bytes[j + 2],
            bytes[j + 3],
            bytes[j + 4],
            bytes[j + 5],
            bytes[j + 6],
            bytes[j + 7],
        ]);
        i += 1;
    }
    limbs
}

#[inline]
pub(crate) fn decode(bytes: &[u8; 52]) -> [u64; 7] {
    let mut limbs = unpack::<7, 6, 52>(bytes);
    limbs[6] = u64::from(u32::from_le_bytes([
        bytes[48], bytes[49], bytes[50], bytes[51],
    ]));
    limbs
}

#[inline]
pub(crate) fn decode_wide(bytes: &[u8; 104]) -> [u64; 14] {
    unpack::<14, 13, 104>(bytes)
}

#[inline]
pub(crate) fn decode_canonical(bytes: &[u8; 52], modulus: &[u64; 7]) -> ([u64; 7], Choice) {
    let mut limbs = decode(bytes);
    let (_, valid) = sub_limbs(&limbs, modulus);
    let mut i = 0;
    while i < 7 {
        limbs[i] = u64::conditional_select(&0, &limbs[i], valid);
        i += 1;
    }
    (limbs, valid)
}

#[inline]
fn adc(a: u64, b: u64, carry: &mut u64) -> u64 {
    let sum = u128::from(a)
        .wrapping_add(u128::from(b))
        .wrapping_add(u128::from(*carry));
    *carry = (sum >> 64) as u64;
    sum as u64
}

#[inline]
fn mac(a: u64, b: u64, c: u64, carry: &mut u64) -> u64 {
    // A limb product plus two limbs is at most 2^128 - 1.
    let word = u128::from(a)
        .wrapping_mul(u128::from(b))
        .wrapping_add(u128::from(c))
        .wrapping_add(u128::from(*carry));
    *carry = (word >> 64) as u64;
    word as u64
}

#[inline]
pub(crate) fn add(a: &[u64; 7], b: &[u64; 7], modulus: &[u64; 7]) -> [u64; 7] {
    // Both moduli are below 2^414, so the sum fits in seven limbs.
    let mut carry = 0;
    let mut sum = [0; 7];
    let mut i = 0;
    while i < 7 {
        sum[i] = adc(a[i], b[i], &mut carry);
        i += 1;
    }
    subtract_modulus(&sum, modulus)
}

#[inline]
fn sub_limbs(a: &[u64; 7], b: &[u64; 7]) -> ([u64; 7], Choice) {
    let mut borrow = false;
    let mut difference = [0; 7];
    let mut i = 0;
    while i < 7 {
        let (limb, borrow_b) = a[i].overflowing_sub(b[i]);
        let (limb, borrow_in) = limb.overflowing_sub(u64::from(borrow));
        borrow = borrow_b | borrow_in;
        difference[i] = limb;
        i += 1;
    }
    (difference, Choice::from(u8::from(borrow)))
}

#[inline]
pub(crate) fn sub(a: &[u64; 7], b: &[u64; 7], modulus: &[u64; 7]) -> [u64; 7] {
    let (mut difference, borrow) = sub_limbs(a, b);
    let mut carry = 0;
    let mut i = 0;
    while i < 7 {
        let correction = u64::conditional_select(&0, &modulus[i], borrow);
        // On borrow the correction wraps away the implicit 2^448.
        difference[i] = adc(difference[i], correction, &mut carry);
        i += 1;
    }
    difference
}

// For an input below twice the modulus, return its canonical representative.
#[inline]
fn subtract_modulus(limbs: &[u64; 7], modulus: &[u64; 7]) -> [u64; 7] {
    let (mut difference, borrow) = sub_limbs(limbs, modulus);
    let mut i = 0;
    while i < 7 {
        difference[i] = u64::conditional_select(&difference[i], &limbs[i], borrow);
        i += 1;
    }
    difference
}

// Multiply the limbs of a in START..END, treating a[START] as the low limb.
#[inline]
fn schoolbook_mul<
    const A: usize,
    const B: usize,
    const N: usize,
    const START: usize,
    const END: usize,
>(
    a: &[u64; A],
    b: &[u64; B],
) -> [u64; N] {
    let mut product = [0; N];
    let mut i = 0;
    while i < END - START {
        let a_limb = a[START + i];
        let mut carry = 0;
        let mut j = 0;
        while j < B {
            product[i + j] = mac(a_limb, b[j], product[i + j], &mut carry);
            j += 1;
        }
        product[i + B] = carry;
        i += 1;
    }
    product
}

#[inline(never)] // Keep the public schoolbook loop in the audited helper.
pub(crate) fn mul(a: &[u64; 7], b: &[u64; 7]) -> [u64; 14] {
    schoolbook_mul::<7, 7, 14, 0, 7>(a, b)
}

#[inline]
pub(crate) fn mul_small(a: &[u64; 7], k: u32) -> [u64; 7] {
    // A field element times a u32 is below 2^446.
    let mut product = [0; 7];
    let mut carry = 0;
    let mut i = 0;
    while i < 7 {
        product[i] = mac(a[i], u64::from(k), 0, &mut carry);
        i += 1;
    }
    product
}

#[inline]
pub(crate) fn square(a: &[u64; 7]) -> [u64; 14] {
    // Accumulate the cross terms once, then double them and add a[i]^2.
    let mut product = [0; 14];
    let mut i = 0;
    while i < 6 {
        let mut carry = 0;
        let mut j = i + 1;
        while j < 7 {
            product[i + j] = mac(a[i], a[j], product[i + j], &mut carry);
            j += 1;
        }
        product[i + 7] = carry;
        i += 1;
    }

    let mut carry = 0;
    i = 0;
    while i < 14 {
        product[i] = adc(product[i], product[i], &mut carry);
        i += 1;
    }

    // The doubled cross terms are below 2^896, so no carry escaped.
    i = 0;
    while i < 7 {
        let limb = u128::from(a[i]);
        let diagonal = limb.wrapping_mul(limb);
        product[2 * i] = adc(product[2 * i], diagonal as u64, &mut carry);
        product[2 * i + 1] = adc(product[2 * i + 1], (diagonal >> 64) as u64, &mut carry);
        i += 1;
    }
    product
}

#[inline]
fn fold_448<const A: usize, const END: usize, const N: usize>(
    limbs: &[u64; A],
    wide_c: &[u64; 4],
) -> [u64; N] {
    // Replace low + 2^448 * high with low + wide_c * high.
    let mut folded = schoolbook_mul::<A, 4, N, 7, END>(limbs, wide_c);
    let mut carry = 0;
    let mut i = 0;
    while i < 7 {
        folded[i] = adc(folded[i], limbs[i], &mut carry);
        i += 1;
    }
    while i < N {
        folded[i] = adc(folded[i], 0, &mut carry);
        i += 1;
    }
    folded
}

#[inline]
fn fold_top<const N: usize, const TOP_BITS: usize>(
    limbs: &[u64; N],
    high_word: u64,
    c: &[u64; 4],
    modulus: &[u64; 7],
) -> [u64; 7] {
    // Split at the modulus bit width and multiply the high part by c.
    let high = (limbs[6] >> TOP_BITS) | (high_word << (64 - TOP_BITS));
    let mut folded = [
        limbs[0],
        limbs[1],
        limbs[2],
        limbs[3],
        limbs[4],
        limbs[5],
        limbs[6] & ((1 << TOP_BITS) - 1),
    ];
    let mut carry = 0;
    let mut i = 0;
    while i < 4 {
        folded[i] = mac(high, c[i], folded[i], &mut carry);
        i += 1;
    }
    while i < 7 {
        folded[i] = adc(folded[i], 0, &mut carry);
        i += 1;
    }
    // The high part is below 2^37 and c below 2^208.
    // Adding high * c to the low part keeps the sum below twice the modulus.
    subtract_modulus(&folded, modulus)
}

#[inline]
pub(crate) fn reduce_narrow<const TOP_BITS: usize>(
    limbs: &[u64; 7],
    c: &[u64; 4],
    modulus: &[u64; 7],
) -> [u64; 7] {
    fold_top::<7, TOP_BITS>(limbs, 0, c, modulus)
}

// The input is below 2^832, so the last of its 14 limbs is zero.
#[inline]
pub(crate) fn reduce_wide<const TOP_BITS: usize>(
    limbs: &[u64; 14],
    c: &[u64; 4],
    wide_c: &[u64; 4],
    modulus: &[u64; 7],
) -> [u64; 7] {
    // wide_c < 2^242, so the first fold is below 2^448 + 2^626 < 2^627.
    let first = fold_448::<14, 13, 10>(limbs, wide_c);
    // The second fold is below 2^448 + 2^(179 + 242) < 2^449.
    let second = fold_448::<10, 10, 8>(&first, wide_c);
    fold_top::<8, TOP_BITS>(&second, second[7], c, modulus)
}

#[inline]
pub(crate) fn select(a: &[u64; 7], b: &[u64; 7], choice: Choice) -> [u64; 7] {
    let mut limbs = [0; 7];
    let mut i = 0;
    while i < 7 {
        limbs[i] = u64::conditional_select(&a[i], &b[i], choice);
        i += 1;
    }
    limbs
}

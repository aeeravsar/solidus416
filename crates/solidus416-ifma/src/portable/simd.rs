//! Lane primitives. Charon treats this module as opaque.

macro_rules! primitive {
    ($op:ident($first:ident $(, $arg:ident)*) => $scalar:expr) => {
        #[inline(always)]
        pub(crate) fn $op(self, $($arg: Self),*) -> Self {
            let mut out = Self::ZERO;
            let mut i = 0;
            while i < self.0.len() {
                let $first = self.0[i];
                $(let $arg = $arg.0[i];)*
                out.0[i] = $scalar;
                i += 1;
            }
            out
        }
    };
}

macro_rules! lanes {
    ($(#[$attr:meta])* $name:ident, $n:literal) => {
        #[derive(Clone, Copy)]
        #[repr(transparent)]
        pub(crate) struct $name([u64; $n]);

        $(#[$attr])*
        impl $name {
            pub(crate) const ZERO: Self = Self::splat(0);
            #[inline(always)]
            pub(crate) const fn splat(x: u64) -> Self { Self::from_array([x; $n]) }
            #[inline(always)]
            pub(crate) const fn from_array(x: [u64; $n]) -> Self {
                Self(x)
            }

            #[inline(always)]
            pub(crate) fn to_array(self) -> [u64; $n] {
                self.0
            }

            primitive!(add(a, b) => a.wrapping_add(b));
            primitive!(sub(a, b) => a.wrapping_sub(b));
            primitive!(and(a, b) => a & b);
            primitive!(or(a, b) => a | b);
            primitive!(xor(a, b) => a ^ b);
            primitive!(shr52(a) => a >> 52);
            primitive!(madd52lo(acc, a, b) => {
                let mask = (1 << 52) - 1;
                let product = u128::from(a & mask) * u128::from(b & mask);
                acc.wrapping_add(product as u64 & mask)
            });
            primitive!(madd52hi(acc, a, b) => {
                let mask = (1 << 52) - 1;
                let product = u128::from(a & mask) * u128::from(b & mask);
                acc.wrapping_add((product >> 52) as u64)
            });

            #[inline(always)]
            pub(crate) fn select(a: Self, b: Self, mask: Self) -> Self {
                a.and(mask.xor(Self::splat(u64::MAX))).or(b.and(mask))
            }

            #[inline(always)]
            pub(crate) fn mask_from_bit(bit: Self) -> Self { Self::ZERO.sub(bit) }
        }
    };
}

// The four-lane API also supplies the selection primitives used by Vec8.
lanes!(
    #[allow(dead_code)]
    Vec4,
    4
);
lanes!(Vec8, 8);

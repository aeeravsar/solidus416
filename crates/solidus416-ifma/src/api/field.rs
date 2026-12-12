//! Packed field arithmetic modulo `2^416 - 2^208 - 1`.

#[cfg(target_arch = "x86_64")]
use crate::avx512::field as avx512;
use crate::portable::field as portable;

macro_rules! field {
    ($name:ident, $width:literal, $doc:literal) => {
        #[doc = $doc]
        #[derive(Clone, Copy)]
        #[repr(transparent)]
        pub struct $name(portable::$name);

        impl $name {
            backend_layout!(portable::$name, avx512::$name);

            /// Packs lane-major radix-2^52 digits, using the low 52 bits of each digit.
            pub fn pack(lanes: &[[u64; 8]; $width]) -> Self {
                dispatch!(
                    Self(portable::$name::pack(lanes)),
                    Self::from_avx(avx512::$name::pack(lanes))
                )
            }

            /// Returns the lane-major radix-2^52 digits of the weakly reduced values.
            pub fn unpack(&self) -> [[u64; 8]; $width] {
                dispatch!(self.0.unpack(), self.as_avx().unpack())
            }

            /// Decodes one little-endian field element per lane.
            pub fn from_bytes_mod_p(bytes: &[[u8; 52]; $width]) -> Self {
                dispatch!(
                    Self(portable::$name::from_bytes_mod_p(bytes)),
                    Self::from_avx(avx512::$name::from_bytes_mod_p(bytes))
                )
            }

            /// Encodes the canonical little-endian representative of each lane.
            pub fn to_bytes(&self) -> [[u8; 52]; $width] {
                dispatch!(self.0.to_bytes(), self.as_avx().to_bytes())
            }

            field_methods! {
                /// Returns the lane-wise sum modulo the field prime.
                add(rhs: &Self => &rhs.0, rhs.as_avx());
                /// Returns the lane-wise difference modulo the field prime.
                sub(rhs: &Self => &rhs.0, rhs.as_avx());
                /// Doubles each lane modulo the field prime.
                double();
                /// Negates each lane modulo the field prime.
                neg();
                /// Returns the lane-wise product modulo the field prime.
                mul(rhs: &Self => &rhs.0, rhs.as_avx());
                /// Squares each lane modulo the field prime.
                square();
                /// Multiplies every lane by the same 32-bit unsigned integer.
                mul_small(k: u32 => k, k);
                /// Inverts each lane, mapping zero to zero.
                invert();
            }
        }
    };
}

macro_rules! field_methods {
    ($($(#[$doc:meta])* $method:ident($($arg:ident: $ty:ty => $portable:expr, $hardware:expr)?);)*) => {
        $(
            $(#[$doc])*
            pub fn $method(&self, $($arg: $ty)?) -> Self {
                dispatch!(
                    Self(self.0.$method($($portable)?)),
                    Self::from_avx(self.as_avx().$method($($hardware)?))
                )
            }
        )*
    };
}

field!(Fe4, 4, "Four packed field elements.");
field!(Fe8, 8, "Eight packed field elements.");

impl Fe8 {
    /// Raises each lane to `(p - 3) / 4`.
    pub fn pow_p_minus_3_div_4(&self) -> Self {
        dispatch!(
            Self(self.0.pow_p_minus_3_div_4()),
            Self::from_avx(self.as_avx().pow_p_minus_3_div_4())
        )
    }
}

#![no_std]
#![forbid(unsafe_code)]
#![warn(missing_docs)]

//! Solidus416 provides X416 Diffie-Hellman, a prime-order group, and SolSig416
//! signatures. Field elements, scalars, and encoded points each use 52 bytes.
//!
//! The default build requires no standard library. The optional `ifma` and
//! `asm` features enable `std` for runtime detection of AVX-512 IFMA with VL
//! and BMI2, ADX, and AVX2, respectively. The dispatch prefers IFMA, then
//! assembly, then portable Rust. When both features are enabled, single-element
//! Decaf compression and decompression and Elligator-2 encoding and decoding
//! prefer `asm`, while `ell2_encode_stealth` prefers `ifma`. The backends accelerate
//! X416, Decaf encoding, and Edwards scalar multiplication, including variable-time
//! verification and MSM.
//!
//! ## X416 Diffie-Hellman
//!
//! ```
//! # #![no_std]
//! # extern crate std;
//! use solidus416::{MontgomeryPoint, diffie_hellman, x416_base};
//!
//! # fn main() {
//! let alice = [0x11; 52];
//! let bob = [0x22; 52];
//! let alice_public = MontgomeryPoint(x416_base(&alice));
//! let bob_public = MontgomeryPoint(x416_base(&bob));
//! let ab = diffie_hellman(&alice, &bob_public).unwrap();
//! let ba = diffie_hellman(&bob, &alice_public).unwrap();
//! assert_eq!(ab.as_bytes(), ba.as_bytes());
//! # }
//! ```
//!
//! ## Solidus416 group operations
//!
//! ```
//! # #![no_std]
//! # extern crate std;
//! use solidus416::{SolidusPoint, Scalar};
//!
//! # fn main() {
//! let scalar = Scalar::from_u64(7);
//! let point = SolidusPoint::hash_to_group(b"example", b"my-app/Solidus416/v1");
//! let product = point * scalar;
//! assert_eq!(product.compress().decompress().unwrap(), product);
//!
//! let base_scalar = Scalar::from_u64(3);
//! let sum = SolidusPoint::vartime_multiscalar_mul(
//!     &[base_scalar, scalar],
//!     &[SolidusPoint::GENERATOR, point],
//! ).unwrap();
//! assert_eq!(sum, SolidusPoint::mul_base(&base_scalar) + product);
//! # }
//! ```
//!
//! ## SolSig416 signatures
//!
//! ```
//! # #![no_std]
//! # extern crate std;
//! use solidus416::sig::SigningKey;
//!
//! # fn main() {
//! let key = SigningKey::from_bytes(&[0x33; 52]).unwrap();
//! let signature = key.sign(b"solidus416").unwrap();
//! assert!(key.verifying_key().verify(b"solidus416", &signature).is_ok());
//! # }
//! ```

pub mod edwards;
pub mod field;
pub mod montgomery;
pub mod scalar;
pub mod shake256;
pub mod sig;
pub mod solidus;

pub use edwards::EdwardsPoint;
pub use field::FieldElement;
pub use montgomery::{
    MontgomeryPoint, SharedSecret, X416_BASEPOINT_BYTES, diffie_hellman, ell2_decode, ell2_encode,
    ell2_encode_stealth, x416, x416_base,
};
pub use scalar::Scalar;
pub use shake256::Shake256;
pub use solidus::{CompressedSolidus, SolidusPoint};

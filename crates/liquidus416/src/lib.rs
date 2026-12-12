#![no_std]
#![forbid(unsafe_code)]
#![warn(missing_docs)]

//! Arithmetic for Liquidus416, the twisted Edwards curve over the Solidus416 scalar field.
//!
//! Use [`SubgroupPoint`] for prime-order group operations and [`ExtendedPoint`] for
//! full-curve operations. Point, field element, and scalar encodings are 52 bytes.
//!
//! ```
//! # #![no_std]
//! # extern crate std;
//! # fn main() {
//! use liquidus416::{Scalar, SubgroupPoint};
//!
//! let point = SubgroupPoint::mul_base(&Scalar::from_u64(7));
//! let encoding = point.to_bytes();
//! let decoded = SubgroupPoint::from_bytes(&encoding);
//! assert!(bool::from(decoded.is_some()));
//! assert_eq!(decoded.unwrap().to_bytes(), encoding);
//! # }
//! ```
//!
//! ```
//! # #![no_std]
//! # extern crate std;
//! # fn main() {
//! use liquidus416::SubgroupPoint;
//!
//! let point = SubgroupPoint::hash_to_curve(b"message", b"my-app/Liquidus416/v1");
//! assert!(bool::from(point.to_extended().is_torsion_free()));
//! # }
//! ```

mod arithmetic;
pub mod edwards;
pub mod field;
pub mod scalar;
pub mod shake256;

pub use edwards::{AffinePoint, CompressedPoint, ExtendedPoint, SubgroupPoint};
pub use field::FieldElement;
pub use scalar::Scalar;
pub use shake256::Shake256;

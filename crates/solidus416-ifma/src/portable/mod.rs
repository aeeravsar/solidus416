// Keep the portable instantiation in safe Rust for Charon extraction.
macro_rules! with_features {
    ($($item:item)*) => { $($item)* };
}

// Borrow packed values for byte conversion.
#[allow(clippy::wrong_self_convention)]
#[path = "../edwards.rs"]
pub(crate) mod edwards;
// Borrow packed values for byte conversion.
#[allow(clippy::wrong_self_convention)]
#[path = "../field.rs"]
pub(crate) mod field;
#[path = "../montgomery.rs"]
pub(crate) mod montgomery;
mod simd;

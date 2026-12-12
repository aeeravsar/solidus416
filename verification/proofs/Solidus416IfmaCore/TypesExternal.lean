module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std

namespace solidus416_ifma

@[reducible]
def portable.simd.Vec4 := Array U64 4#usize

@[reducible]
def portable.simd.Vec8 := Array U64 8#usize

/-- Release representation of a constant-time choice. -/
@[reducible]
def subtle.Choice := U8

/-- The value stored in the Rust wrapper. -/
structure zeroize.Zeroizing (Z : Type _) where
  value : Z

end solidus416_ifma

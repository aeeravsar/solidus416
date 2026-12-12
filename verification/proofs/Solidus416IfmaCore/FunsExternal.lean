module
public import Solidus416IfmaCore.Types
public import Solidus416Core.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace solidus416_ifma
open portable

def subtle.Choice.Insts.CoreConvertFromU8.from (b : U8) : Result subtle.Choice :=
  ok b

def U8.Insts.SubtleConstantTimeEq.ct_eq (a b : U8) : Result subtle.Choice :=
  ok (if a == b then 1#u8 else 0#u8)

noncomputable def U64.Insts.SubtleConditionallySelectable.conditional_select
    (a b : U64) (choice : subtle.Choice) : Result U64 :=
  _root_.U64.Insts.SubtleConditionallySelectable.conditional_select a b choice

def U64.Insts.SubtleConditionallySelectable.conditional_swap
    (a b : U64) (choice : subtle.Choice) : Result (U64 × U64) :=
  let mask := U64.wrapping_sub 0#u64 (core.convert.num.FromU64U8.from choice)
  let delta := mask &&& (a ^^^ b)
  ok (a ^^^ delta, b ^^^ delta)

/-- The volatile write replaces the value by its Rust default. -/
def zeroize.Zeroize.Blanket.zeroize
    {Z : Type _} (defaultInst : zeroize.DefaultIsZeroes Z) (_ : Z) : Result Z :=
  defaultInst.coredefaultDefaultInst.default

def zeroize.Zeroize.arrayElements {Z : Type _} (inst : zeroize.Zeroize Z) :
    {n : Nat} → Aeneas.Data.ListN.ListN Z n → Result (Aeneas.Data.ListN.ListN Z n)
  | _, .nil => ok .nil
  | _, .cons x xs => do
    let x ← inst.zeroize x
    let xs ← zeroize.Zeroize.arrayElements inst xs
    ok (.cons x xs)

def Array.Insts.ZeroizeZeroize.zeroize
    {Z : Type _} {N : Usize} (inst : zeroize.Zeroize Z) (x : Array Z N) :
    Result (Array Z N) := do
  let cells ← zeroize.Zeroize.arrayElements inst x.list
  ok ⟨cells⟩

def zeroize.Zeroizing.new {Z : Type _} (_ : zeroize.Zeroize Z) (x : Z) :
    Result (zeroize.Zeroizing Z) :=
  ok ⟨x⟩

def zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref {Z : Type _} (_ : zeroize.Zeroize Z)
    (x : zeroize.Zeroizing Z) : Result Z :=
  ok x.value

def zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut {Z : Type _}
    (_ : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
    Result (Z × (Z → zeroize.Zeroizing Z)) :=
  ok (x.value, zeroize.Zeroizing.mk)

namespace portable.simd

/-- Construct a packed value in ascending lane order. -/
def lanes {T : Type} (n : Usize) (f : Fin n.val → T) : Array T n :=
  Array.from (List.ofFn f) (by simp)

def mapLanes {n : Usize} (f : U64 → U64) (a : Array U64 n) : Array U64 n :=
  lanes n fun i => f a[i.val]!

def zipLanes {n : Usize} (f : U64 → U64 → U64) (a b : Array U64 n) : Array U64 n :=
  lanes n fun i => f a[i.val]! b[i.val]!

def zip3Lanes {n : Usize} (f : U64 → U64 → U64 → U64) (a b c : Array U64 n) :
    Array U64 n :=
  lanes n fun i => f a[i.val]! b[i.val]! c[i.val]!

abbrev radix : Nat := 2^52

/-- The two multiplicands contribute only their low 52 bits. -/
def product (a b : U64) : Nat := (a.val % radix) * (b.val % radix)

/-- VPMADD52LUQ adds the low 52 bits of the product, modulo 2^64. -/
def madd52Low (acc a b : U64) : U64 :=
  UScalar.mk (BitVec.ofNat 64 (acc.val + product a b % radix))

/-- VPMADD52HUQ adds bits 52 through 103 of the product, modulo 2^64. -/
def madd52High (acc a b : U64) : U64 :=
  UScalar.mk (BitVec.ofNat 64 (acc.val + product a b / radix))

def shift52 (a : U64) : U64 :=
  UScalar.mk (a.bv >>> (52 : Nat))

def selectLane (a b mask : U64) : U64 :=
  (a &&& (mask ^^^ 18446744073709551615#u64)) ||| (b &&& mask)

end portable.simd

def portable.simd.Vec4.splat (x : U64) : Result simd.Vec4 :=
  ok (Array.repeat 4#usize x)

def portable.simd.Vec4.ZERO : Result simd.Vec4 :=
  simd.Vec4.splat 0#u64

def portable.simd.Vec4.from_array (x : Array U64 4#usize) : Result simd.Vec4 :=
  ok x

def portable.simd.Vec4.to_array (x : simd.Vec4) : Result (Array U64 4#usize) :=
  ok x

def portable.simd.Vec4.Insts.CoreCloneClone.clone (x : simd.Vec4) :
    Result simd.Vec4 :=
  ok x

def portable.simd.Vec4.add (a b : simd.Vec4) : Result simd.Vec4 :=
  ok (simd.zipLanes U64.wrapping_add a b)

def portable.simd.Vec4.sub (a b : simd.Vec4) : Result simd.Vec4 :=
  ok (simd.zipLanes U64.wrapping_sub a b)

def portable.simd.Vec4.and (a b : simd.Vec4) : Result simd.Vec4 :=
  ok (simd.zipLanes (· &&& ·) a b)

def portable.simd.Vec4.or (a b : simd.Vec4) : Result simd.Vec4 :=
  ok (simd.zipLanes (· ||| ·) a b)

def portable.simd.Vec4.xor (a b : simd.Vec4) : Result simd.Vec4 :=
  ok (simd.zipLanes (· ^^^ ·) a b)

def portable.simd.Vec4.shr52 (a : simd.Vec4) : Result simd.Vec4 :=
  ok (simd.mapLanes simd.shift52 a)

def portable.simd.Vec4.madd52lo (acc a b : simd.Vec4) : Result simd.Vec4 :=
  ok (simd.zip3Lanes simd.madd52Low acc a b)

def portable.simd.Vec4.madd52hi (acc a b : simd.Vec4) : Result simd.Vec4 :=
  ok (simd.zip3Lanes simd.madd52High acc a b)

def portable.simd.Vec4.select (a b mask : simd.Vec4) : Result simd.Vec4 :=
  ok (simd.zip3Lanes simd.selectLane a b mask)

def portable.simd.Vec4.mask_from_bit (bit : simd.Vec4) : Result simd.Vec4 :=
  ok (simd.mapLanes (U64.wrapping_sub 0#u64) bit)

def portable.simd.Vec8.splat (x : U64) : Result simd.Vec8 :=
  ok (Array.repeat 8#usize x)

def portable.simd.Vec8.ZERO : Result simd.Vec8 :=
  simd.Vec8.splat 0#u64

def portable.simd.Vec8.from_array (x : Array U64 8#usize) : Result simd.Vec8 :=
  ok x

def portable.simd.Vec8.to_array (x : simd.Vec8) : Result (Array U64 8#usize) :=
  ok x

def portable.simd.Vec8.Insts.CoreCloneClone.clone (x : simd.Vec8) :
    Result simd.Vec8 :=
  ok x

def portable.simd.Vec8.add (a b : simd.Vec8) : Result simd.Vec8 :=
  ok (simd.zipLanes U64.wrapping_add a b)

def portable.simd.Vec8.sub (a b : simd.Vec8) : Result simd.Vec8 :=
  ok (simd.zipLanes U64.wrapping_sub a b)

def portable.simd.Vec8.and (a b : simd.Vec8) : Result simd.Vec8 :=
  ok (simd.zipLanes (· &&& ·) a b)

def portable.simd.Vec8.or (a b : simd.Vec8) : Result simd.Vec8 :=
  ok (simd.zipLanes (· ||| ·) a b)

def portable.simd.Vec8.xor (a b : simd.Vec8) : Result simd.Vec8 :=
  ok (simd.zipLanes (· ^^^ ·) a b)

def portable.simd.Vec8.shr52 (a : simd.Vec8) : Result simd.Vec8 :=
  ok (simd.mapLanes simd.shift52 a)

def portable.simd.Vec8.madd52lo (acc a b : simd.Vec8) : Result simd.Vec8 :=
  ok (simd.zip3Lanes simd.madd52Low acc a b)

def portable.simd.Vec8.madd52hi (acc a b : simd.Vec8) : Result simd.Vec8 :=
  ok (simd.zip3Lanes simd.madd52High acc a b)

def portable.simd.Vec8.select (a b mask : simd.Vec8) : Result simd.Vec8 :=
  ok (simd.zip3Lanes simd.selectLane a b mask)

def portable.simd.Vec8.mask_from_bit (bit : simd.Vec8) : Result simd.Vec8 :=
  ok (simd.mapLanes (U64.wrapping_sub 0#u64) bit)

end solidus416_ifma

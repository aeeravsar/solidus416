import Solidus416Core.EdwardsBaseProofs
import Solidus416IfmaCore.FieldLaneProofs

/-! The fixed-base table in the IFMA MIR uses the verified Solidus416 comb coordinates. -/

open Aeneas Aeneas.Std Result ControlFlow
open Solidus416Core.FieldProofs (array_write_loop_spec index_ok loop_last loop_next next_index
  read_set update_ok)
open Solidus416Math.Edwards (Coords ExtendedCoords ExtendedOnCurve OnCurve ProjEq)
open Solidus416Core.EdwardsCoreProofs (extendedSum extendedSum_complete pointClass)
open Solidus416Core.EdwardsBaseProofs (affineModel ValidAffine combWeight)
open solidus416_ifma solidus416_ifma.portable

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024

namespace Solidus416IfmaCore.EdwardsProofs

instance : Inhabited basepoint_table.AffineNiels := ⟨basepoint_table.AffineNiels.IDENTITY⟩

def toScalarAffine (point : basepoint_table.AffineNiels) : solidus416.edwards.AffineNiels :=
  ⟨point.x, point.y, point.k_xy⟩

/-! ### Coordinate layout for batched points -/

instance : Inhabited edwards.EdwardsPoint := ⟨edwards.EdwardsPoint.IDENTITY⟩

private abbrev DigitRows := Array FieldProofs.Limbs 8#usize

private theorem pack_coordinates (p : Array edwards.EdwardsPoint 8#usize) :
    ∃ x y z t,
      edwards.EdwardsPoint8.pack_loop p (Array.repeat 8#usize field.ZERO)
        (Array.repeat 8#usize field.ZERO) (Array.repeat 8#usize field.ZERO) (Array.repeat 8#usize field.ZERO) 0#usize = ok (x,y,z,t) ∧
      ∀ l < 8, x[l]! = p[l]!.x ∧ y[l]! = p[l]!.y ∧ z[l]! = p[l]!.z ∧ t[l]! = p[l]!.t := by
  let body (s : DigitRows × DigitRows × DigitRows × DigitRows × Usize) :=
    edwards.EdwardsPoint8.pack_loop.body p s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
  have run (x y z t : DigitRows) (i : Usize) (hi : i.val ≤ 8)
      (pre : ∀ l < i.val, x[l]! = p[l]!.x ∧ y[l]! = p[l]!.y ∧ z[l]! = p[l]!.z ∧ t[l]! = p[l]!.t) :
      ∃ a b c d, loop body (x,y,z,t,i) = ok (a,b,c,d) ∧
        ∀ l < 8, a[l]! = p[l]!.x ∧ b[l]! = p[l]!.y ∧ c[l]! = p[l]!.z ∧ d[l]! = p[l]!.t := by
    generalize ht : 8 - i.val = fuel
    induction fuel generalizing x y z t i with
    | zero =>
      exact ⟨x,y,z,t,loop_last (by
        simp only [body, edwards.EdwardsPoint8.pack_loop.body,
          show ¬ i < 8#usize from Nat.not_lt.mpr (by omega : 8 ≤ i.val), ite_false]),
        fun l hl => pre l (by omega)⟩
    | succ fuel ih =>
      have ilt : i.val < 8 := by omega
      have h := Nat.le_trans (by omega : i.val + 1 ≤ 8) (by decide : 8 ≤ UScalar.cMax .Usize)
      let j := Usize.ofNat (i.val + 1) h
      have hj : j.val = i.val + 1 := rfl
      have inc : i + 1#usize = ok j := next_index _ _ h
      let point := p[i.val]!
      have step : body (x,y,z,t,i) = ok
          (cont (x.set i point.x, y.set i point.y, z.set i point.z, t.set i point.t, j)) := by
        simp only [body, edwards.EdwardsPoint8.pack_loop.body, show i < 8#usize from ilt,
          ite_true, index_ok p i ilt, bind_ok, update_ok x i p[i.val]!.x ilt, update_ok y i p[i.val]!.y ilt,
          update_ok z i p[i.val]!.z ilt, update_ok t i p[i.val]!.t ilt, inc]
        rfl
      obtain ⟨a,b,c,d,er,hr⟩ := ih (x.set i point.x) (y.set i point.y) (z.set i point.z) (t.set i point.t)
        j (by omega) (fun l hl => by
          by_cases eq : i.val = l
          · have bound : l < 8 := by omega
            rw [read_set x i point.x l eq bound, read_set y i point.y l eq bound,
              read_set z i point.z l eq bound, read_set t i point.t l eq bound, ← eq]
            exact ⟨rfl,rfl,rfl,rfl⟩
          · simp only [Array.getElem!_Nat_set_ne _ _ _ _ eq]
            exact pre l (by omega)) (by omega)
      exact ⟨a,b,c,d,loop_next step er,hr⟩
  exact run _ _ _ _ 0#usize (by decide) (fun l h => (Nat.not_lt_zero l h).elim)

theorem edwards8_pack (p : Array edwards.EdwardsPoint 8#usize) :
    ∃ r, edwards.EdwardsPoint8.pack p = ok r ∧ ∀ l < 8, ∀ i < 8,
      (r.x[i]!)[l]! = (p[l]!.x)[i]! ∧
      (r.y[i]!)[l]! = (p[l]!.y)[i]! ∧
      (r.z[i]!)[l]! = (p[l]!.z)[i]! ∧
      (r.t[i]!)[l]! = (p[l]!.t)[i]! := by
  obtain ⟨xs,ys,zs,ts,e,h⟩ := pack_coordinates p
  obtain ⟨x,ex,hx⟩ := FieldProofs.fe8_pack_limbs xs
  obtain ⟨y,ey,hy⟩ := FieldProofs.fe8_pack_limbs ys
  obtain ⟨z,ez,hz⟩ := FieldProofs.fe8_pack_limbs zs
  obtain ⟨t,et,ht⟩ := FieldProofs.fe8_pack_limbs ts
  refine ⟨⟨x,y,z,t⟩, ?_, fun l hl i hi => ?_⟩
  · simp only [edwards.EdwardsPoint8.pack, e, bind_ok]
    change (do
      let u ← field.Fe8.pack_limbs xs
      let v ← field.Fe8.pack_limbs ys
      let w ← field.Fe8.pack_limbs zs
      let t ← field.Fe8.pack_limbs ts
      ok (⟨u,v,w,t⟩ : edwards.EdwardsPoint8)) = _
    simp only [ex, ey, ez, et, bind_tc_eq, bind_ok]
  · obtain ⟨lx,ly,lz,lt⟩ := h l hl
    simp only [hx l hl i hi, hy l hl i hi, hz l hl i hi, ht l hl i hi, lx, ly, lz, lt, and_self]

theorem edwards8_unpack (p : edwards.EdwardsPoint8) :
    ∃ r, edwards.EdwardsPoint8.unpack p = ok r ∧ ∀ l < 8, ∀ i < 8,
      (r[l]!.x)[i]! = (p.x[i]!)[l]! ∧
      (r[l]!.y)[i]! = (p.y[i]!)[l]! ∧
      (r[l]!.z)[i]! = (p.z[i]!)[l]! ∧
      (r[l]!.t)[i]! = (p.t[i]!)[l]! := by
  obtain ⟨xs,ex,hx⟩ := FieldProofs.fe8_unpack p.x
  obtain ⟨ys,ey,hy⟩ := FieldProofs.fe8_unpack p.y
  obtain ⟨zs,ez,hz⟩ := FieldProofs.fe8_unpack p.z
  obtain ⟨ts,et,ht⟩ := FieldProofs.fe8_unpack p.t
  let make (l : Nat) : edwards.EdwardsPoint := ⟨xs[l]!,ys[l]!,zs[l]!,ts[l]!⟩
  have run : ∃ r,
      edwards.EdwardsPoint8.unpack_loop xs ys zs ts
        (Array.repeat 8#usize edwards.EdwardsPoint.IDENTITY) 0#usize = ok r ∧
      ∀ l < 8, r[l]! = make l := by
    unfold edwards.EdwardsPoint8.unpack_loop
    apply array_write_loop_spec (fun (out,i) => edwards.EdwardsPoint8.unpack_loop.body xs ys zs ts out i)
      (fun out i => (out,i)) make
    · intro out i hi
      have h := Nat.le_trans (by change i.val < 8 at hi; omega : i.val + 1 ≤ 8)
        (by decide : 8 ≤ UScalar.cMax .Usize)
      let j := Usize.ofNat (i.val + 1) h
      have inc : i + 1#usize = ok j := next_index _ _ h
      have u : Array.update out i ⟨xs[i.val]!,ys[i.val]!,zs[i.val]!,ts[i.val]!⟩ =
          ok (out.set i (make i.val)) := update_ok out i _ hi
      refine ⟨j,rfl,?_⟩
      simp only [edwards.EdwardsPoint8.unpack_loop.body, show i < 8#usize from hi, ite_true,
        index_ok xs i hi, index_ok ys i hi, index_ok zs i hi, index_ok ts i hi, bind_ok, u, inc]
    · intro out i hi
      simp only [edwards.EdwardsPoint8.unpack_loop.body, show ¬ i < 8#usize from Nat.not_lt.mpr hi,
        ite_false]
    · decide
    · exact fun l h => (Nat.not_lt_zero l h).elim
  obtain ⟨r,er,hr⟩ := run
  refine ⟨r, by simp only [edwards.EdwardsPoint8.unpack, ex, ey, ez, et, er, bind_ok],
    fun l hl i hi => ?_⟩
  rw [hr l hl]
  exact ⟨hx l hl i hi,hy l hl i hi,hz l hl i hi,ht l hl i hi⟩


/-! ### Batched group operations -/

open FieldProofs (Valid laneField fe8_add fe8_sub fe8_double fe8_mul_small)
open FieldProductProofs (fe8_mul fe8_square)
open Solidus416Math.PrimeP (F)

def valid8 (p : edwards.EdwardsPoint8) : Prop :=
  Valid p.x ∧ Valid p.y ∧ Valid p.z ∧ Valid p.t

def model8 (p : edwards.EdwardsPoint8) (l : Nat) : Coords :=
  ⟨laneField p.x l, laneField p.y l, laneField p.z l⟩

def extended8 (p : edwards.EdwardsPoint8) (l : Nat) : ExtendedCoords :=
  ⟨laneField p.x l, laneField p.y l, laneField p.z l, laneField p.t l⟩

abbrev on8 (p : edwards.EdwardsPoint8) (l : Nat) : Prop := ExtendedOnCurve (extended8 p l)

theorem edwards8_double (p : edwards.EdwardsPoint8) (hp : valid8 p) :
    ∃ r, edwards.EdwardsPoint8.double p = ok r ∧ valid8 r ∧
      ∀ l < 8, model8 r l = Solidus416Math.Edwards.double (model8 p l) ∧
        laneField r.x l * laneField r.y l = laneField r.z l * laneField r.t l := by
  obtain ⟨x2, ex2, hx2, lx2⟩ := fe8_square p.x hp.1
  obtain ⟨y2, ey2, hy2, ly2⟩ := fe8_square p.y hp.2.1
  obtain ⟨z2, ez2, hz2, lz2⟩ := fe8_square p.z hp.2.2.1
  obtain ⟨xy, exy, hxy, lxy⟩ := fe8_add p.x p.y hp.1 hp.2.1
  obtain ⟨xy2, exy2, hxy2, lxy2⟩ := fe8_square xy hxy
  obtain ⟨g, eg, hg, lg⟩ := fe8_add x2 y2 hx2 hy2
  obtain ⟨e, ee, he, le⟩ := fe8_sub xy2 g hxy2 hg
  obtain ⟨zz, ezz, hzz, lzz⟩ := fe8_double z2 hz2
  obtain ⟨f, ef, hf, lf⟩ := fe8_sub g zz hg hzz
  obtain ⟨h, eh, hh, lh⟩ := fe8_sub x2 y2 hx2 hy2
  obtain ⟨x, ex, hx, lx⟩ := fe8_mul e f he hf
  obtain ⟨y, ey, hy, ly⟩ := fe8_mul g h hg hh
  obtain ⟨z, ez, hz, lz⟩ := fe8_mul f g hf hg
  obtain ⟨t, et, ht, lt⟩ := fe8_mul e h he hh
  refine ⟨⟨x,y,z,t⟩, ?_, ⟨hx,hy,hz,ht⟩, ?_⟩
  · simp only [edwards.EdwardsPoint8.double, ex2, ey2, ez2, exy, exy2, eg, ee, ezz,
      ef, eh, ex, ey, ez, et, bind_ok]
  · intro l hl
    constructor
    · simp only [model8, Solidus416Math.Edwards.double, Coords.mk.injEq, lx l hl, ly l hl,
      lz l hl, le l hl, lf l hl, lh l hl, lg l hl, lzz l hl, lxy2 l hl, lxy l hl,
      lx2 l hl, ly2 l hl, lz2 l hl]
      exact ⟨by grobner, by grobner, by grobner⟩
    · simp only [lx l hl, ly l hl, lz l hl, lt l hl]
      clear * - e f g h l
      grobner

private def nielsExtended8 (q : edwards.AffineNiels8) (l : Nat) : ExtendedCoords :=
  ⟨laneField q.x l, laneField q.y l, 1, laneField q.x l * laneField q.y l⟩

private theorem finish_add8 (p : edwards.EdwardsPoint8) (qx qy c z : field.Fe8)
    (hp : valid8 p) (hx : Valid qx) (hy : Valid qy) (hc : Valid c) (hz : Valid z)
    (Q : Nat → ExtendedCoords)
    (lx : ∀ l < 8, laneField qx l = (Q l).x)
    (ly : ∀ l < 8, laneField qy l = (Q l).y)
    (lc : ∀ l < 8, laneField c l = (44875 : F) * (laneField p.t l * (Q l).t))
    (lz : ∀ l < 8, laneField z l = laneField p.z l * (Q l).z) :
    ∃ r, edwards.EdwardsPoint8.finish_add p qx qy c z = ok r ∧ valid8 r ∧
      ∀ l < 8, extended8 r l = extendedSum (extended8 p l) (Q l) := by
  obtain ⟨a, ea, va, la⟩ := fe8_mul p.x qx hp.1 hx
  obtain ⟨b, eb, vb, lb⟩ := fe8_mul p.y qy hp.2.1 hy
  obtain ⟨u, eu, vu, lu⟩ := fe8_add p.x p.y hp.1 hp.2.1
  obtain ⟨v, ev, vv, lv⟩ := fe8_add qx qy hx hy
  obtain ⟨uv, euv, vuv, luv⟩ := fe8_mul u v vu vv
  obtain ⟨s, es, vs, ls⟩ := fe8_sub uv a vuv va
  obtain ⟨e, ee, ve, le⟩ := fe8_sub s b vs vb
  obtain ⟨f, ef, vf, lf⟩ := fe8_sub z c hz hc
  obtain ⟨g, eg, vg, lg⟩ := fe8_add z c hz hc
  obtain ⟨h, eh, vh, lh⟩ := fe8_sub b a vb va
  obtain ⟨X, eX, vX, lX⟩ := fe8_mul e g ve vg
  obtain ⟨Y, eY, vY, lY⟩ := fe8_mul f h vf vh
  obtain ⟨Z, eZ, vZ, lZ⟩ := fe8_mul f g vf vg
  obtain ⟨T, eT, vT, lT⟩ := fe8_mul e h ve vh
  refine ⟨⟨X,Y,Z,T⟩, ?_, ⟨vX,vY,vZ,vT⟩, ?_⟩
  · simp only [edwards.EdwardsPoint8.finish_add, ea, eb, eu, ev, euv, es, ee, ef, eg, eh,
      eX, eY, eZ, eT, bind_ok]
  · intro l hl
    simp only [extended8, extendedSum, lX l hl, lY l hl, lZ l hl, lT l hl, le l hl, lf l hl,
      lg l hl, lh l hl, ls l hl, luv l hl, lu l hl, lv l hl, la l hl, lb l hl, lx l hl,
      ly l hl, lc l hl, lz l hl]

theorem edwards8_add (p q : edwards.EdwardsPoint8) (hp : valid8 p) (hq : valid8 q) :
    ∃ r, edwards.EdwardsPoint8.add p q = ok r ∧ valid8 r ∧
      ∀ l < 8, extended8 r l = extendedSum (extended8 p l) (extended8 q l) := by
  obtain ⟨tt, ett, vtt, ltt⟩ := fe8_mul p.t q.t hp.2.2.2 hq.2.2.2
  obtain ⟨c, ec, vc, lc⟩ := fe8_mul_small tt edwards.MINUS_D vtt
  obtain ⟨z, ez, vz, lz⟩ := fe8_mul p.z q.z hp.2.2.1 hq.2.2.1
  obtain ⟨r, er, vr, lr⟩ := finish_add8 p q.x q.y c z hp hq.1 hq.2.1 vc vz (extended8 q)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun l hl => by
      rw [lc l hl, ltt l hl, edwards.MINUS_D.eq_def]
      exact mul_comm _ _) lz
  exact ⟨r, by simp only [edwards.EdwardsPoint8.add, ett, ec, ez, er, bind_ok], vr, lr⟩

theorem edwards8_add_complete (p q : edwards.EdwardsPoint8) (hp : valid8 p) (hq : valid8 q)
    (onP : ∀ l < 8, on8 p l) (onQ : ∀ l < 8, on8 q l) :
    ∃ r, edwards.EdwardsPoint8.add p q = ok r ∧ valid8 r ∧
      ∀ l < 8, on8 r l ∧ ProjEq (model8 r l) (Solidus416Math.Edwards.add (model8 p l) (model8 q l)) := by
  obtain ⟨r, er, vr, lr⟩ := edwards8_add p q hp hq
  refine ⟨r, er, vr, fun l hl => ?_⟩
  have h := extendedSum_complete (onP l hl) (onQ l hl)
  rwa [← lr l hl] at h

theorem edwards8_double_complete (p : edwards.EdwardsPoint8) (hp : valid8 p)
    (onP : ∀ l < 8, on8 p l) :
    ∃ r, edwards.EdwardsPoint8.double p = ok r ∧ valid8 r ∧
      ∀ l < 8, on8 r l ∧ model8 r l = Solidus416Math.Edwards.double (model8 p l) := by
  obtain ⟨r, er, vr, lr⟩ := edwards8_double p hp
  refine ⟨r, er, vr, fun l hl => ?_⟩
  obtain ⟨eq, ht⟩ := lr l hl
  have h : OnCurve (model8 r l) := by
    rw [eq]
    exact Solidus416Math.Edwards.double_complete (onP l hl).1
  exact ⟨⟨h, ht⟩, eq⟩

theorem edwards8_add_niels (p : edwards.EdwardsPoint8) (q : edwards.AffineNiels8) (hp : valid8 p)
    (onP : ∀ l < 8, on8 p l) (hx : Valid q.x) (hy : Valid q.y) (hk : Valid q.k_xy)
    (k : ∀ l < 8, laneField q.k_xy l = (44875 : F) * (laneField q.x l * laneField q.y l))
    (onQ : ∀ l < 8, OnCurve (Solidus416Math.Edwards.affine (laneField q.x l) (laneField q.y l))) :
    ∃ r, edwards.EdwardsPoint8.add_niels p q = ok r ∧ valid8 r ∧
      ∀ l < 8, on8 r l ∧ ProjEq (model8 r l)
        (Solidus416Math.Edwards.add (model8 p l) (Solidus416Math.Edwards.affine (laneField q.x l) (laneField q.y l))) := by
  obtain ⟨c, ec, vc, lc⟩ := fe8_mul p.t q.k_xy hp.2.2.2 hk
  obtain ⟨r, er, vr, lr⟩ := finish_add8 p q.x q.y c p.z hp hx hy vc hp.2.2.1
    (nielsExtended8 q) (fun _ _ => rfl) (fun _ _ => rfl) (fun l hl => by
      rw [lc l hl, k l hl]
      unfold nielsExtended8
      dsimp only
      clear * - p q l
      grobner) (fun l _ => by simp only [nielsExtended8, mul_one])
  refine ⟨r, by simp only [edwards.EdwardsPoint8.add_niels, ec, er, bind_ok], vr, fun l hl => ?_⟩
  have on : ExtendedOnCurve (nielsExtended8 q l) := ⟨onQ l hl, by simp only [nielsExtended8, one_mul]⟩
  have hr := extendedSum_complete (onP l hl) on
  rwa [← lr l hl] at hr

/-! ### Single-point group operations using four packed coordinate products -/

open Solidus416Core.FieldProofs (ValidRust toField)
open FieldLaneProofs (quad quad_valid mul_quads square_quad zero_valid)
open FieldCodecProofs (add_limbs sub_limbs mul_small_limbs)
open FieldProofs (Limbs)

def validPoint (p : edwards.EdwardsPoint) : Prop :=
  ValidRust p.x ∧ ValidRust p.y ∧ ValidRust p.z ∧ ValidRust p.t

def modelPoint (p : edwards.EdwardsPoint) : Coords :=
  ⟨toField p.x, toField p.y, toField p.z⟩

def extendedPoint (p : edwards.EdwardsPoint) : ExtendedCoords :=
  ⟨toField p.x, toField p.y, toField p.z, toField p.t⟩

abbrev onPoint (p : edwards.EdwardsPoint) : Prop := ExtendedOnCurve (extendedPoint p)

theorem edwards_double (p : edwards.EdwardsPoint) (hp : validPoint p) :
    ∃ r, edwards.EdwardsPoint.double p = ok r ∧ validPoint r ∧
      modelPoint r = Solidus416Math.Edwards.double (modelPoint p) ∧
      toField r.x * toField r.y = toField r.z * toField r.t := by
  obtain ⟨xy, exy, vxy, lxy⟩ := add_limbs p.x p.y hp.1 hp.2.1
  obtain ⟨s, pack, sq, ep, eq, es, vs, ls⟩ := square_quad (quad p.x p.y p.z xy)
    (quad_valid p.x p.y p.z xy hp.1 hp.2.1 hp.2.2.1 vxy)
  let x2 := s[0]!
  let y2 := s[1]!
  let z2 := s[2]!
  let xy2 := s[3]!
  obtain ⟨g,eg,vg,lg⟩ := add_limbs x2 y2 (vs 0 (by decide)) (vs 1 (by decide))
  obtain ⟨e,ee,ve,le⟩ := sub_limbs xy2 g (vs 3 (by decide)) vg
  obtain ⟨zz,ezz,vzz,lzz⟩ := add_limbs z2 z2 (vs 2 (by decide)) (vs 2 (by decide))
  obtain ⟨f,ef,vf,lf⟩ := sub_limbs g zz vg vzz
  obtain ⟨h,eh,vh,lh⟩ := sub_limbs x2 y2 (vs 0 (by decide)) (vs 1 (by decide))
  obtain ⟨r,l,rhs,prod,el,er,ea,eu,vr,lr⟩ := mul_quads
    (quad e g f e) (quad f h g h)
    (quad_valid e g f e ve vg vf ve)
    (quad_valid f h g h vf vh vg vh)
  refine ⟨⟨r[0]!,r[1]!,r[2]!,r[3]!⟩, ?_, ⟨vr 0 (by decide),vr 1 (by decide),vr 2 (by decide),vr 3 (by decide)⟩, ?_⟩
  · simp only [quad, x2, y2, z2, xy2] at ep el er eg ee ezz ef eh
    simp only [edwards.EdwardsPoint.double, exy, ep, eq, es, eg, ee, ezz, ef, eh, el, er, ea, eu,
      index_ok (n := 4#usize) _ 0#usize (by decide), index_ok (n := 4#usize) _ 1#usize (by decide),
      index_ok (n := 4#usize) _ 2#usize (by decide), index_ok (n := 4#usize) _ 3#usize (by decide),
      show (0#usize : Usize).val = 0 from rfl, show (1#usize : Usize).val = 1 from rfl,
      show (2#usize : Usize).val = 2 from rfl, show (3#usize : Usize).val = 3 from rfl, bind_ok]
  · have x : toField r[0]! = toField e * toField f := lr 0 (by decide)
    have y : toField r[1]! = toField g * toField h := lr 1 (by decide)
    have z : toField r[2]! = toField f * toField g := lr 2 (by decide)
    have lx2 : toField x2 = toField p.x ^ 2 := ls 0 (by decide)
    have ly2 : toField y2 = toField p.y ^ 2 := ls 1 (by decide)
    have lz2 : toField z2 = toField p.z ^ 2 := ls 2 (by decide)
    have lxy2 : toField xy2 = toField xy ^ 2 := ls 3 (by decide)
    constructor
    · simp only [modelPoint, Solidus416Math.Edwards.double, Coords.mk.injEq, x,y,z,le,lf,lg,lh,
      lzz,lx2,ly2,lz2,lxy2,lxy]
      exact ⟨by grobner, by grobner, by grobner⟩
    · have t : toField r[3]! = toField e * toField h := lr 3 (by decide)
      change toField r[0]! * toField r[1]! = toField r[2]! * toField r[3]!
      rw [x,y,z,t]
      clear * - e f g h
      grobner

private theorem mul_limbs (a b : Limbs) (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, (do
      let pa ← field.Fe4.pack_limbs (quad a field.ZERO field.ZERO field.ZERO)
      let pb ← field.Fe4.pack_limbs (quad b field.ZERO field.ZERO field.ZERO)
      let p ← field.Fe4.mul pa pb
      let out ← field.Fe4.unpack p
      Array.index_usize out 0#usize) = ok r ∧ ValidRust r ∧ toField r = toField a * toField b := by
  obtain ⟨out, _, _, _, ea, eb, em, eu, vo, lo⟩ := mul_quads
    (quad a field.ZERO field.ZERO field.ZERO) (quad b field.ZERO field.ZERO field.ZERO)
    (quad_valid a _ _ _ ha zero_valid zero_valid zero_valid)
    (quad_valid b _ _ _ hb zero_valid zero_valid zero_valid)
  exact ⟨out[0]!, by simp only [ea, eb, em, eu, bind_ok, index_ok out 0#usize (by decide),
    show (0#usize).val = 0 from rfl], vo 0 (by decide), lo 0 (by decide)⟩

private theorem finish_add (a b c z xy : Limbs)
    (ha : ValidRust a) (hb : ValidRust b) (hc : ValidRust c) (hz : ValidRust z) (hxy : ValidRust xy)
    (P Q : ExtendedCoords)
    (la : toField a = P.x * Q.x) (lb : toField b = P.y * Q.y)
    (lc : toField c = (44875 : F) * (P.t * Q.t)) (lz : toField z = P.z * Q.z)
    (lxy : toField xy = (P.x + P.y) * (Q.x + Q.y)) :
    ∃ r, edwards.EdwardsPoint.finish_add a b c z xy = ok r ∧ validPoint r ∧
      extendedPoint r = extendedSum P Q := by
  obtain ⟨u, eu, vu, lu⟩ := sub_limbs xy a hxy ha
  obtain ⟨e, ee, ve, le⟩ := sub_limbs u b vu hb
  obtain ⟨f, ef, vf, lf⟩ := sub_limbs z c hz hc
  obtain ⟨g, eg, vg, lg⟩ := add_limbs z c hz hc
  obtain ⟨h, eh, vh, lh⟩ := sub_limbs b a hb ha
  obtain ⟨out, _, _, _, el, er, em, eo, vo, lo⟩ := mul_quads
    (quad e f f e) (quad g h g h) (quad_valid e f f e ve vf vf ve) (quad_valid g h g h vg vh vg vh)
  refine ⟨⟨out[0]!,out[1]!,out[2]!,out[3]!⟩, ?_,
    ⟨vo 0 (by decide), vo 1 (by decide), vo 2 (by decide), vo 3 (by decide)⟩, ?_⟩
  · simp only [quad] at el er
    simp only [edwards.EdwardsPoint.finish_add, eu, ee, ef, eg, eh, el, er, em, eo, bind_ok,
      index_ok out 0#usize (by decide), index_ok out 1#usize (by decide),
      index_ok out 2#usize (by decide), index_ok out 3#usize (by decide),
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl]
  · have X : toField out[0]! = toField e * toField g := lo 0 (by decide)
    have Y : toField out[1]! = toField f * toField h := lo 1 (by decide)
    have Z : toField out[2]! = toField f * toField g := lo 2 (by decide)
    have T : toField out[3]! = toField e * toField h := lo 3 (by decide)
    simp only [extendedPoint, extendedSum, X, Y, Z, T, le, lf, lg, lh, lu, la, lb, lc, lz, lxy]

theorem edwards_add (p q : edwards.EdwardsPoint) (hp : validPoint p) (hq : validPoint q) :
    ∃ r, edwards.EdwardsPoint.add p q = ok r ∧ validPoint r ∧
      extendedPoint r = extendedSum (extendedPoint p) (extendedPoint q) := by
  obtain ⟨s, es, vs, ls⟩ := add_limbs p.x p.y hp.1 hp.2.1
  obtain ⟨t, et, vt, lt⟩ := add_limbs q.x q.y hq.1 hq.2.1
  obtain ⟨out, _, _, _, el, er, em, eu, vo, lo⟩ := mul_quads
    (quad p.x p.y s p.t) (quad q.x q.y t q.t)
    (quad_valid p.x p.y s p.t hp.1 hp.2.1 vs hp.2.2.2)
    (quad_valid q.x q.y t q.t hq.1 hq.2.1 vt hq.2.2.2)
  obtain ⟨c, ec, vc, lc⟩ := mul_small_limbs out[3]! edwards.MINUS_D (vo 3 (by decide))
  obtain ⟨z, ez, vz, lz⟩ := mul_limbs p.z q.z hp.2.2.1 hq.2.2.1
  have lxy : toField out[2]! = (toField p.x + toField p.y) * (toField q.x + toField q.y) := by
    have eq : toField out[2]! = toField s * toField t := lo 2 (by decide)
    rw [eq, ls, lt]
  have lC : toField c = (44875 : F) * (toField p.t * toField q.t) := by
    have eq : toField out[3]! = toField p.t * toField q.t := lo 3 (by decide)
    rw [lc, eq, edwards.MINUS_D.eq_def]
    exact mul_comm _ _
  obtain ⟨r, eR, hR, lR⟩ := finish_add out[0]! out[1]! c z out[2]! (vo 0 (by decide))
    (vo 1 (by decide)) vc vz (vo 2 (by decide)) (extendedPoint p) (extendedPoint q)
    (lo 0 (by decide)) (lo 1 (by decide)) lC lz lxy
  refine ⟨r, ?_, hR, lR⟩
  simp only [quad] at el er
  simp only [edwards.EdwardsPoint.add, es, et, el, er, em, eu, bind_ok,
    index_ok out 0#usize (by decide), index_ok out 1#usize (by decide), index_ok out 2#usize (by decide),
    index_ok out 3#usize (by decide), show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl, ec]
  have call := congrArg (fun op => op >>= fun z =>
    edwards.EdwardsPoint.finish_add out[0]! out[1]! c z out[2]!) ez
  simpa only [quad, bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, bind_tc_ok] using
    call.trans (by simpa only [bind_ok, bind_tc_ok] using eR)

theorem edwards_add_complete (p q : edwards.EdwardsPoint) (hp : validPoint p) (hq : validPoint q)
    (onP : onPoint p) (onQ : onPoint q) :
    ∃ r, edwards.EdwardsPoint.add p q = ok r ∧ validPoint r ∧ onPoint r ∧
      ProjEq (modelPoint r) (Solidus416Math.Edwards.add (modelPoint p) (modelPoint q)) := by
  obtain ⟨r, er, vr, lr⟩ := edwards_add p q hp hq
  refine ⟨r, er, vr, ?_⟩
  have h := extendedSum_complete onP onQ
  rwa [← lr] at h

theorem edwards_add_niels (p : edwards.EdwardsPoint) (q : basepoint_table.AffineNiels) (hp : validPoint p)
    (onP : onPoint p) (vq : ValidAffine (toScalarAffine q)) (onQ : OnCurve (affineModel (toScalarAffine q))) :
    ∃ r, edwards.EdwardsPoint.add_niels p q = ok r ∧ validPoint r ∧ onPoint r ∧
      ProjEq (modelPoint r) (Solidus416Math.Edwards.add (modelPoint p) (affineModel (toScalarAffine q))) := by
  obtain ⟨s, es, vs, ls⟩ := add_limbs p.x p.y hp.1 hp.2.1
  obtain ⟨t, et, vt, lt⟩ := add_limbs q.x q.y vq.1 vq.2.1
  obtain ⟨out, _, _, _, el, er, em, eu, vo, lo⟩ := mul_quads
    (quad p.x p.y s p.t) (quad q.x q.y t q.k_xy)
    (quad_valid p.x p.y s p.t hp.1 hp.2.1 vs hp.2.2.2)
    (quad_valid q.x q.y t q.k_xy vq.1 vq.2.1 vt vq.2.2.1)
  let Q : ExtendedCoords := ⟨toField q.x, toField q.y, 1, toField q.x * toField q.y⟩
  have lxy : toField out[2]! = (toField p.x + toField p.y) * (toField q.x + toField q.y) := by
    have eq : toField out[2]! = toField s * toField t := lo 2 (by decide)
    rw [eq, ls, lt]
  have lC : toField out[3]! = (44875 : F) * (toField p.t * Q.t) := by
    have eq : toField out[3]! = toField p.t * toField q.k_xy := lo 3 (by decide)
    have hk : toField q.k_xy = (44875 : F) * (toField q.x * toField q.y) := vq.2.2.2
    rw [eq, hk]
    dsimp only [Q]
    clear * - p q
    grobner
  obtain ⟨r, eR, hR, lR⟩ := finish_add out[0]! out[1]! out[3]! p.z out[2]! (vo 0 (by decide))
    (vo 1 (by decide)) (vo 3 (by decide)) hp.2.2.1 (vo 2 (by decide)) (extendedPoint p) Q
    (lo 0 (by decide)) (lo 1 (by decide)) lC (by simp only [extendedPoint, Q, mul_one]) lxy
  have hQ : ExtendedOnCurve Q := ⟨onQ, by simp only [Q, one_mul]⟩
  have h := extendedSum_complete onP hQ
  rw [← lR] at h
  refine ⟨r, ?_, hR, h⟩
  simp only [quad] at el er
  simp only [edwards.EdwardsPoint.add_niels, es, et, el, er, em, eu, bind_ok,
    index_ok out 0#usize (by decide), index_ok out 1#usize (by decide), index_ok out 2#usize (by decide),
    index_ok out 3#usize (by decide), show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl, eR]

theorem edwards_double_complete (p : edwards.EdwardsPoint) (hp : validPoint p) (onP : onPoint p) :
    ∃ r, edwards.EdwardsPoint.double p = ok r ∧ validPoint r ∧ onPoint r ∧
      modelPoint r = Solidus416Math.Edwards.double (modelPoint p) := by
  obtain ⟨r, er, vr, eq, consistent⟩ := edwards_double p hp
  have h : OnCurve (modelPoint r) := by
    rw [eq]
    exact Solidus416Math.Edwards.double_complete onP.1
  exact ⟨r, er, vr, ⟨h, consistent⟩, eq⟩

end Solidus416IfmaCore.EdwardsProofs

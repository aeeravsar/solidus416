import Solidus416IfmaCore.FieldProofs

/-! Refinement of the four-by-four IFMA product schedules. -/

open Aeneas Aeneas.Std Result ControlFlow
open solidus416_ifma solidus416_ifma.portable
open Solidus416Core.FieldProofs (index_ok loop_next loop_last update_ok)
open Solidus416IfmaCore.FieldProofs (Packed laneDigit)
open Solidus416IfmaCore.FieldArithmetic (B value)

set_option Elab.async false
set_option maxHeartbeats 90000

namespace Solidus416IfmaCore.FieldProductProofs

private def usize (n : Nat) : Usize :=
  if h : n ≤ UScalar.cMax .Usize then Usize.ofNat n h else 0#usize

private theorem small_fits (n : Nat) (h : n ≤ 16) : n ≤ UScalar.cMax .Usize :=
  h.trans (by decide)

private theorem usize_val (n : Nat) (h : n ≤ 16) : (usize n).val = n := by
  unfold usize
  rw [dite_eq_left (small_fits n h)]
  rfl

private theorem usize_zero : usize 0 = 0#usize := by decide

private theorem usize_add (m n : Nat) (h : m+n ≤ 16) :
    usize m + usize n = ok (usize (m+n)) := by
  have hm := usize_val m (by omega)
  have hn := usize_val n (by omega)
  have hs : (usize m).val + (usize n).val ≤ UScalar.cMax .Usize := by
    rw [hm, hn]
    exact small_fits _ h
  rw [Solidus416Core.FieldProofs.next_index _ _ hs]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [usize_val _ h]
  change (usize m).val + (usize n).val = _
  rw [hm, hn]

private theorem usize_one : usize 1 = 1#usize := by decide

private theorem usize_next (n : Nat) (h : n < 16) :
    usize n + 1#usize = ok (usize (n+1)) := by
  rw [← usize_one]
  exact usize_add _ _ (by omega)

private theorem usize_lt (m n : Nat) (hm : m ≤ 16) (hn : n ≤ 16) :
    usize m < usize n ↔ m < n := by
  change (usize m).val < (usize n).val ↔ _
  rw [usize_val _ hm, usize_val _ hn]

private theorem usize_lt4 (n : Nat) (h : n ≤ 16) : usize n < 4#usize ↔ n < 4 := by
  change (usize n).val < 4 ↔ _
  rw [usize_val _ h]

private theorem usize_read {T : Type} [Inhabited T] {n : Usize} (a : Array T n)
    (i : Nat) (h : i ≤ 16) (hi : i < n.val) : a.index_usize (usize i) = ok a[i]! := by
  have hv := usize_val i h
  simpa only [hv] using index_ok a (usize i) (hv.symm ▸ hi)

private theorem usize_write {T : Type} {n : Usize} (a : Array T n)
    (i : Nat) (x : T) (h : i ≤ 16) (hi : i < n.val) :
    a.update (usize i) x = ok (a.set (usize i) x) := by
  have hv := usize_val i h
  exact update_ok a (usize i) x (hv.symm ▸ hi)

private theorem run_range {S State Out : Type}
    (body : State → Result (ControlFlow State Out)) (state : S → Usize → State)
    (finish : S → Out) (step : S → Nat → S) (limit : Nat)
    (advance : ∀ s i, i < limit →
      body (state s (usize i)) = ok (cont (state (step s i) (usize (i+1)))))
    (stop : ∀ s, body (state s (usize limit)) = ok (done (finish s)))
    (s : S) (start : Nat) (h : start ≤ limit) :
    loop body (state s (usize start)) =
      ok (finish ((List.range' start (limit-start)).foldl step s)) := by
  generalize hf : limit - start = fuel
  induction fuel generalizing start s with
  | zero =>
    have eq : start = limit := by omega
    subst start
    exact loop_last (stop s)
  | succ fuel ih =>
    rw [List.range'_succ, List.foldl_cons]
    exact loop_next (advance s start (by omega))
      (by simpa only [show limit-(start+1) = fuel by omega] using
        ih (step s start) (start+1) (by omega) (by omega))

private def zeros (w : Usize) : Packed w := Array.repeat 8#usize (Array.repeat w 0#u64)

private def accumulate {w : Usize} (cols : Packed w) (x y : Array U64 w)
    (k : Nat) : Packed w :=
  (cols.set (usize k) (simd.zip3Lanes simd.madd52Low cols[k]! x y)).set
    (usize (k+1)) (simd.zip3Lanes simd.madd52High cols[k+1]! x y)

private def row {w n : Usize} (a b : Array (Array U64 w) n)
    (off i start : Nat) (cols : Packed w) : Packed w :=
  (List.range' start (4-start)).foldl
    (fun acc j => accumulate acc a[off+i]! b[off+j]! (i+j)) cols

private def productColumns {w n : Usize} (a b : Array (Array U64 w) n)
    (off : Nat) : Packed w :=
  (List.range 4).foldl (fun cols i => row a b off i 0 cols) (zeros w)

private theorem read_after_neighbor {w : Usize} (cols : Packed w) (x : Array U64 w)
    (i : Nat) (h : i ≤ 16) : (cols.set (usize i) x)[i+1]! = cols[i+1]! :=
  Array.getElem!_Nat_set_ne _ _ _ _ (by rw [usize_val _ h]; omega)

local macro "product_row_proof" "[" ty:term "," lhs:term "," rhs:term ","
    off:term "," offsetBound:term "," sizeBound:term "," rowIdx:term "," colIdx:term ","
    numRows:term "," numCols:term "," scan:ident "," body:ident "," lo:ident "," hi:ident "]" :
    tactic =>
  `(tactic| (
    have hoff : $off + 4 ≤ ($ty : Usize).val := $offsetBound
    have hsize : ($ty : Usize).val ≤ 8 := $sizeBound
    have hi : $rowIdx < 4 := $numRows
    have hj : $colIdx ≤ 4 := $numCols
    unfold $scan row
    apply run_range (fun (out,j) => $body $lhs $rhs (usize $off) (usize ($rowIdx)) out j)
      (fun out j => (out,j)) id
    · intro out j hj
      have h₁ : $off + ($rowIdx) < ($ty : Usize).val := by omega
      have h₂ : $off + j < ($ty : Usize).val := by omega
      have hc₁ : ($rowIdx)+j < (8#usize : Usize).val := by change ($rowIdx)+j < 8; omega
      have hc₂ : ($rowIdx)+j+1 < (8#usize : Usize).val := by change ($rowIdx)+j+1 < 8; omega
      have hl := (usize_lt4 j (by omega)).2 hj
      unfold $body $lo $hi accumulate
      simp only [hl, ite_true, usize_add $off ($rowIdx) (by omega), usize_add $off j (by omega),
        usize_add ($rowIdx) j (by omega), usize_next (($rowIdx)+j) (by omega), usize_next j (by omega), usize_read $lhs _ (by omega) h₁,
        usize_read $rhs _ (by omega) h₂, usize_read out (($rowIdx)+j) (by omega) hc₁,
        usize_read _ (($rowIdx)+j+1) (by omega) hc₂, usize_write _ (($rowIdx)+j) _ (by omega) hc₁,
        usize_write _ (($rowIdx)+j+1) _ (by omega) hc₂, read_after_neighbor _ _ (($rowIdx)+j) (by omega), bind_ok]
    · intro out
      have he : ¬ usize 4 < 4#usize := by rw [usize_lt4 4 (by decide)]; decide
      unfold $body
      simp only [he, ite_false, id]
    · exact hj))

local macro "product_schedule" "[" width:term "," lhs:term "," rhs:term ","
    off:term "," hinner:term "," run:ident "," outer:ident "," obody:ident ","
    zero:ident "," splat:ident "]" :
    tactic =>
  `(tactic| (
    have houter :
        $outer $lhs $rhs (usize $off) (zeros $width) (usize 0) =
          ok (productColumns $lhs $rhs $off) := by
      unfold $outer productColumns
      have h := run_range (fun (out,i) => $obody $lhs $rhs (usize $off) out i)
        (fun out i => (out,i)) id (fun out i => row $lhs $rhs $off i 0 out) 4
        (fun out i hi => by
          have hl := (usize_lt4 i (by omega)).2 hi
          unfold $obody
          rw [← usize_zero]
          have hr := ($hinner) i 0 hi (by decide) out
          simp only [hl, ite_true, hr, usize_next i (by omega), bind_ok])
        (fun out => by
          have he : ¬ usize 4 < 4#usize := by rw [usize_lt4 4 (by decide)]; decide
          unfold $obody
          simp only [he, ite_false, id])
        (zeros $width) 0 (by decide)
      exact h
    unfold $run $zero $splat
    rw [bind_ok]
    exact houter))

private theorem fe4_product_row {n : Usize} (a b : Array simd.Vec4 n) (off : Nat)
    (hoff : off+4 ≤ n.val) (hs : n.val ≤ 8) (i start : Nat) (hi : i < 4) (hj : start ≤ 4)
    (cols : Packed 4#usize) :
    field.Fe4.mul4_loop0_loop0 a b (usize off) cols (usize i) (usize start) =
      ok (row a b off i start cols) := by
  product_row_proof [n, a, b, off, hoff, hs, i, start, hi, hj,
    field.Fe4.mul4_loop0_loop0, field.Fe4.mul4_loop0_loop0.body,
    simd.Vec4.madd52lo, simd.Vec4.madd52hi]

private theorem fe4_product_schedule {n : Usize} (a b : Array simd.Vec4 n)
    (off : Nat) (hoff : off+4 ≤ n.val) (hs : n.val ≤ 8) :
    field.Fe4.mul4 a b (usize off) = ok (productColumns a b off) := by
  product_schedule [4#usize, a, b, off, fe4_product_row a b off hoff hs,
    field.Fe4.mul4, field.Fe4.mul4_loop0, field.Fe4.mul4_loop0.body,
    simd.Vec4.ZERO, simd.Vec4.splat]

private theorem fe8_product_row {n : Usize} (a b : Array simd.Vec8 n) (off : Nat)
    (hoff : off+4 ≤ n.val) (hs : n.val ≤ 8) (i start : Nat) (hi : i < 4) (hj : start ≤ 4)
    (cols : Packed 8#usize) :
    field.Fe8.mul4_loop0_loop0 a b (usize off) cols (usize i) (usize start) =
      ok (row a b off i start cols) := by
  product_row_proof [n, a, b, off, hoff, hs, i, start, hi, hj,
    field.Fe8.mul4_loop0_loop0, field.Fe8.mul4_loop0_loop0.body,
    simd.Vec8.madd52lo, simd.Vec8.madd52hi]

private theorem fe8_product_schedule {n : Usize} (a b : Array simd.Vec8 n)
    (off : Nat) (hoff : off+4 ≤ n.val) (hs : n.val ≤ 8) :
    field.Fe8.mul4 a b (usize off) = ok (productColumns a b off) := by
  product_schedule [8#usize, a, b, off, fe8_product_row a b off hoff hs,
    field.Fe8.mul4, field.Fe8.mul4_loop0, field.Fe8.mul4_loop0.body,
    simd.Vec8.ZERO, simd.Vec8.splat]

/-! ### Lane semantics of the multiply-accumulates -/

private theorem zip3_read {w : Usize} (f : U64 → U64 → U64 → U64) (a b c : Array U64 w)
    (i : Nat) (hi : i < w.val) : (simd.zip3Lanes f a b c)[i]! = f a[i]! b[i]! c[i]! := by
  unfold simd.zip3Lanes simd.lanes
  rw [Array.getElem!_Nat_eq, Array.from_val]
  have bound : i < (List.ofFn (fun j : Fin w.val => f a[j.val]! b[j.val]! c[j.val]!)).length := by
    simpa
  rw [getElem!_pos _ i bound, List.getElem_ofFn]

private def contribution (p k c : Nat) : Nat :=
  if c = k then p % B else if c = k+1 then p / B else 0

private theorem accumulate_digit {w : Usize} (out : Packed w) (x y : Array U64 w)
    (i c l : Nat) (hi : i+1 < 8) (hc : c < 8) (hl : l < w.val) :
    laneDigit (accumulate out x y i) l c =
      (laneDigit out l c + contribution (simd.product x[l]! y[l]!) i c) % 2^64 := by
  have hv : (usize i).val = i := usize_val i (by omega)
  have hv' : (usize (i+1)).val = i+1 := usize_val (i+1) (by omega)
  by_cases e : c = i
  · subst c
    unfold accumulate laneDigit contribution
    rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega : (usize (i+1)).val ≠ i),
      Solidus416Core.FieldProofs.read_set (n := 8#usize) _ _ _ i hv (show i < 8 by omega),
      zip3_read _ _ _ _ l hl, ite_eq_left rfl]
    rfl
  · by_cases e' : c = i+1
    · subst c
      unfold accumulate laneDigit contribution
      rw [Solidus416Core.FieldProofs.read_set (n := 8#usize) _ _ _ (i+1) hv' (show i+1 < 8 from hi),
        zip3_read _ _ _ _ l hl, ite_eq_right e, ite_eq_left rfl]
      rfl
    · unfold accumulate laneDigit contribution
      rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega : (usize (i+1)).val ≠ c),
        Array.getElem!_Nat_set_ne _ _ _ _ (by omega : (usize i).val ≠ c),
        ite_eq_right e, ite_eq_right e', Nat.add_zero, Nat.mod_eq_of_lt]
      exact ((out[c]!)[l]!).bv.isLt

private def pairs : List (Nat × Nat) :=
  (List.range 4).flatMap fun i => (List.range 4).map fun j => (i,j)

private def addPair {w n : Usize} (a b : Array (Array U64 w) n) (off : Nat)
    (out : Packed w) (q : Nat × Nat) : Packed w :=
  accumulate out a[off+q.1]! b[off+q.2]! (q.1+q.2)

private theorem product_fold {w n : Usize} (a b : Array (Array U64 w) n) (off : Nat) :
    productColumns a b off = pairs.foldl (addPair a b off) (zeros w) := by
  simp only [productColumns, pairs, List.foldl_flatMap, List.foldl_map, row, addPair]
  rfl

private def pairPart (a b : Nat → Nat) (c : Nat) (q : Nat × Nat) : Nat :=
  contribution (a q.1 * b q.2) (q.1+q.2) c

private def columnSum (a b : Nat → Nat) (schedule : List (Nat × Nat)) (c : Nat) : Nat :=
  (schedule.map (pairPart a b c)).sum

private theorem accumulate_fold {w n : Usize} (a b : Array (Array U64 w) n)
    (off : Nat) (schedule : List (Nat × Nat)) (c l : Nat) (hc : c < 8) (hl : l < w.val)
    (hs : ∀ q ∈ schedule, q.1 < 4 ∧ q.2 < 4)
    (ha : ∀ i < 4, (a[off+i]!)[l]!.val < B)
    (hb : ∀ i < 4, (b[off+i]!)[l]!.val < B)
    (out : Packed w) :
    laneDigit (schedule.foldl (addPair a b off) out) l c =
      (laneDigit out l c + columnSum (fun i => (a[off+i]!)[l]!.val)
        (fun i => (b[off+i]!)[l]!.val) schedule c) % 2^64 := by
  induction schedule generalizing out with
  | nil =>
    simp only [List.foldl_nil, columnSum, List.map_nil, List.sum_nil, Nat.add_zero]
    exact (Nat.mod_eq_of_lt (((out[c]!)[l]!).bv.isLt)).symm
  | cons q rest ih =>
    have hq := hs q (by simp)
    simp only [List.foldl_cons]
    rw [ih (fun q h => hs q (List.mem_cons_of_mem _ h)), addPair,
      accumulate_digit _ _ _ _ _ _ (by omega) hc hl]
    rw [show columnSum _ _ (q :: rest) c = pairPart (fun i => (a[off+i]!)[l]!.val)
        (fun i => (b[off+i]!)[l]!.val) c q + columnSum _ _ rest c by rfl]
    simp only [pairPart, simd.product, simd.radix,
      Nat.mod_eq_of_lt (ha q.1 hq.1), Nat.mod_eq_of_lt (hb q.2 hq.2)]
    rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem pairs_small (q : Nat × Nat) (h : q ∈ pairs) : q.1 < 4 ∧ q.2 < 4 := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨i, hi, j, hj, he⟩ := h
  subst q
  exact ⟨hi,hj⟩

private theorem part_bound (x y k c : Nat) (hx : x < B) (hy : y < B) :
    contribution (x*y) k c < B := by
  unfold contribution
  split
  · exact Nat.mod_lt _ (by decide)
  split
  · apply (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).2
    have hm : x*y ≤ (B-1)*(B-1) := Nat.mul_le_mul (by omega) (by omega)
    exact hm.trans_lt (by decide)
  · decide

private def hit (c : Nat) (q : Nat × Nat) : Bool :=
  c == q.1+q.2 || c == q.1+q.2+1

private theorem column_count (c : Nat) (hc : c < 8) : (pairs.filter (hit c)).length ≤ 7 := by
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem column_sum_bound (a b : Nat → Nat) (schedule : List (Nat × Nat)) (c : Nat)
    (hs : ∀ q ∈ schedule, q.1 < 4 ∧ q.2 < 4)
    (ha : ∀ i < 4, a i < B) (hb : ∀ i < 4, b i < B) :
    columnSum a b schedule c ≤ (schedule.filter (hit c)).length * (B-1) := by
  induction schedule with
  | nil => simp only [columnSum, List.map_nil, List.sum_nil, List.filter_nil, List.length_nil,
      Nat.zero_mul, Nat.le_refl]
  | cons q rest ih =>
    have hq := hs q (by simp)
    have hr := ih (fun q h => hs q (List.mem_cons_of_mem _ h))
    have hp := part_bound (a q.1) (b q.2) (q.1+q.2) c (ha q.1 hq.1) (hb q.2 hq.2)
    change pairPart a b c q + columnSum a b rest c ≤ _
    by_cases h : hit c q = true
    · simp only [List.filter_cons, h, ite_true, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      change pairPart a b c q < B at hp
      omega
    · have hh : hit c q = false := Bool.eq_false_iff.mpr h
      have hz : pairPart a b c q = 0 := by
        simp only [hit, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hh
        simp only [pairPart, contribution, ite_eq_right hh.1, ite_eq_right hh.2]
      simpa only [List.filter_cons, hh, Bool.false_eq_true, ite_false, hz, Nat.zero_add] using hr

private theorem product_columns_lane {w n : Usize} (a b : Array (Array U64 w) n)
    (off c l : Nat) (hc : c < 8) (hl : l < w.val)
    (ha : ∀ i < 4, (a[off+i]!)[l]!.val < B)
    (hb : ∀ i < 4, (b[off+i]!)[l]!.val < B) :
    laneDigit (productColumns a b off) l c =
      columnSum (fun i => (a[off+i]!)[l]!.val) (fun i => (b[off+i]!)[l]!.val) pairs c ∧
    laneDigit (productColumns a b off) l c < 7*B := by
  rw [product_fold, accumulate_fold a b off pairs c l hc hl pairs_small ha hb]
  have h0 : laneDigit (zeros w) l c = 0 := by
    unfold laneDigit zeros
    rw [Solidus416Core.FieldProofs.read_repeat (n := 8#usize) _ c hc,
      Solidus416Core.FieldProofs.read_repeat _ l hl]
    rfl
  rw [h0, Nat.zero_add]
  have hcount := column_count c hc
  have h := (column_sum_bound _ _ pairs c pairs_small ha hb).trans
    (Nat.mul_le_mul_right (B-1) hcount)
  have he : 7 * (B-1) < 7 * B ∧ 7 * (B-1) < 2^64 := by decide
  rw [Nat.mod_eq_of_lt (h.trans_lt he.2)]
  exact ⟨rfl,h.trans_lt he.1⟩


private theorem value_part (p k : Nat) (hk : k+1 < 8) :
    value (contribution p k) 8 = B^k*p := by
  have eq := Nat.mod_add_div p B
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [value, contribution, B, Nat.reducePow, Nat.reduceAdd,
      Nat.reduceEqDiff, ↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.add_zero] <;>
    simp only [B, Nat.reducePow] at eq <;> omega

private theorem columns_mass (a b : Nat → Nat) (schedule : List (Nat × Nat))
    (hs : ∀ q ∈ schedule, q.1 < 4 ∧ q.2 < 4) :
    value (columnSum a b schedule) 8 =
      (schedule.map (fun q => B^(q.1+q.2)*(a q.1*b q.2))).sum := by
  induction schedule with
  | nil => simp [columnSum, value]
  | cons q rest ih =>
    have h := hs q (by simp)
    rw [show columnSum a b (q::rest) =
        (fun c => pairPart a b c q + columnSum a b rest c) from rfl,
      FieldArithmetic.value_add, ih (fun q h => hs q (List.mem_cons_of_mem _ h))]
    unfold pairPart
    rw [value_part _ _ (by omega)]
    rfl

private theorem product_mass (a b : Nat → Nat) :
    value (columnSum a b pairs) 8 = value a 4 * value b 4 := by
  rw [columns_mass a b pairs pairs_small]
  change
    ([B^0*(a 0*b 0), B^1*(a 0*b 1), B^2*(a 0*b 2), B^3*(a 0*b 3),
      B^1*(a 1*b 0), B^2*(a 1*b 1), B^3*(a 1*b 2), B^4*(a 1*b 3),
      B^2*(a 2*b 0), B^3*(a 2*b 1), B^4*(a 2*b 2), B^5*(a 2*b 3),
      B^3*(a 3*b 0), B^4*(a 3*b 1), B^5*(a 3*b 2), B^6*(a 3*b 3)] : List Nat).sum =
      value a 4 * value b 4
  simp only [value, List.sum_cons, List.sum_nil]
  ring

private theorem product_columns_spec {w n : Usize} (a b : Array (Array U64 w) n) (off : Nat)
    (ha : ∀ l < w.val, ∀ i < 4, (a[off+i]!)[l]!.val < B)
    (hb : ∀ l < w.val, ∀ i < 4, (b[off+i]!)[l]!.val < B) :
    (∀ l < w.val, ∀ c < 8, laneDigit (productColumns a b off) l c < 7*B) ∧
      ∀ l < w.val, value (laneDigit (productColumns a b off) l) 8 =
        value (fun i => (a[off+i]!)[l]!.val) 4 * value (fun i => (b[off+i]!)[l]!.val) 4 := by
  refine ⟨fun l hl c hc => (product_columns_lane a b off c l hc hl (ha l hl) (hb l hl)).2, ?_⟩
  intro l hl
  rw [FieldArithmetic.value_congr (fun c hc =>
    (product_columns_lane a b off c l hc hl (ha l hl) (hb l hl)).1)]
  exact product_mass _ _

theorem fe4_mul4 (a b : Array simd.Vec4 n) (off : Nat) (hoff : off+4 ≤ n.val) (hs : n.val ≤ 8)
    (ha : ∀ l < 4, ∀ i < 4, (a[off+i]!)[l]!.val < B)
    (hb : ∀ l < 4, ∀ i < 4, (b[off+i]!)[l]!.val < B) :
    ∃ r, field.Fe4.mul4 a b (usize off) = ok r ∧
      (∀ l < 4, ∀ c < 8, laneDigit r l c < 7*B) ∧
      ∀ l < 4, value (laneDigit r l) 8 =
        value (fun i => (a[off+i]!)[l]!.val) 4 * value (fun i => (b[off+i]!)[l]!.val) 4 :=
  ⟨_, fe4_product_schedule a b off hoff hs, product_columns_spec a b off ha hb⟩

theorem fe8_mul4 (a b : Array simd.Vec8 n) (off : Nat) (hoff : off+4 ≤ n.val) (hs : n.val ≤ 8)
    (ha : ∀ l < 8, ∀ i < 4, (a[off+i]!)[l]!.val < B)
    (hb : ∀ l < 8, ∀ i < 4, (b[off+i]!)[l]!.val < B) :
    ∃ r, field.Fe8.mul4 a b (usize off) = ok r ∧
      (∀ l < 8, ∀ c < 8, laneDigit r l c < 7*B) ∧
      ∀ l < 8, value (laneDigit r l) 8 =
        value (fun i => (a[off+i]!)[l]!.val) 4 * value (fun i => (b[off+i]!)[l]!.val) 4 :=
  ⟨_, fe8_product_schedule a b off hoff hs, product_columns_spec a b off ha hb⟩


/-! ### The normalized sum of the lower and upper halves -/

private def addVec {w : Usize} : Array U64 w → Array U64 w → Array U64 w :=
  simd.zipLanes U64.wrapping_add

private def maskVec {w : Usize} (a : Array U64 w) : Array U64 w :=
  simd.zipLanes (· &&& ·) a (Array.repeat w 4503599627370495#u64)

private def shiftVec {w : Usize} : Array U64 w → Array U64 w :=
  simd.mapLanes simd.shift52

private def halfStep {w : Usize} (a : Packed w)
    (st : Array (Array U64 w) 4#usize × Array U64 w) (i : Nat) :
    Array (Array U64 w) 4#usize × Array U64 w :=
  let wide := addVec (addVec a[i]! a[i+4]!) st.2
  (st.1.set (usize i) (maskVec wide), shiftVec wide)

private def halfRun {w : Usize} (a : Packed w) (n : Nat) :
    Array (Array U64 w) 4#usize × Array U64 w :=
  (List.range n).foldl (halfStep a)
    (Array.repeat 4#usize (Array.repeat w 0#u64), Array.repeat w 0#u64)

private def halfSum {w : Usize} (a : Packed w) :
    Array (Array U64 w) 4#usize × Array U64 w :=
  halfRun a 4

local macro "half_schedule" "[" lhs:term "," width:term "," run:ident "," scan:ident ","
    body:ident "," zero:ident "," splat:ident "," add:ident "," andOp:ident "," shr:ident "]" :
    tactic =>
  `(tactic| (
    have hscan :
        $scan $lhs (Array.repeat $width 4503599627370495#u64)
          (Array.repeat 4#usize (Array.repeat $width 0#u64)) (Array.repeat $width 0#u64)
          (usize 0) = ok (halfSum $lhs) := by
      unfold $scan halfSum halfRun
      rw [← show List.range' 0 (4-0) = List.range 4 by decide]
      refine run_range (fun (out,c,i) => $body $lhs
        (Array.repeat $width 4503599627370495#u64) out c i)
        (fun (out,c) i => (out,c,i)) id (halfStep $lhs) 4 ?_ ?_
        (Array.repeat 4#usize (Array.repeat $width 0#u64), Array.repeat $width 0#u64) 0 (by decide)
      · rintro ⟨out,c⟩ i hi
        have h₁ : i < (8#usize : Usize).val := by change i < 8; omega
        have h₂ : i+4 < (8#usize : Usize).val := by change i+4 < 8; omega
        have ho : i < (4#usize : Usize).val := hi
        have hl := (usize_lt i 4 (by omega) (by decide)).2 hi
        unfold $body $add $andOp $shr halfStep addVec maskVec shiftVec
        have eq4 : usize 4 = 4#usize := by decide
        simp only [hl, ite_true, ← eq4, usize_add i 4 (by omega), usize_next i (by omega),
          usize_read $lhs i (by omega) h₁, usize_read $lhs (i+4) (by omega) h₂,
          usize_write out i _ (by omega) ho, bind_ok]
      · rintro ⟨out,c⟩
        have he : ¬ usize 4 < 4#usize := by rw [usize_lt4 4 (by decide)]; decide
        unfold $body
        simp only [he, ite_false, id]
    have mask : field.MASK = ok 4503599627370495#u64 := by
      unfold field.MASK
      change Std.bind (ok 4503599627370496#u64) _ = _
      rw [bind_ok]
      rfl
    unfold $run $zero $splat
    rw [mask, bind_ok, bind_ok, bind_ok, ← usize_zero]
    exact hscan))

private theorem fe4_half_schedule (a : field.Fe4) :
    field.Fe4.sum_halves a = ok (halfSum a) := by
  half_schedule [a, 4#usize, field.Fe4.sum_halves, field.Fe4.sum_halves_loop,
    field.Fe4.sum_halves_loop.body, simd.Vec4.ZERO, simd.Vec4.splat, simd.Vec4.add,
    simd.Vec4.and, simd.Vec4.shr52]

private theorem fe8_half_schedule (a : field.Fe8) :
    field.Fe8.sum_halves a = ok (halfSum a) := by
  half_schedule [a, 8#usize, field.Fe8.sum_halves, field.Fe8.sum_halves_loop,
    field.Fe8.sum_halves_loop.body, simd.Vec8.ZERO, simd.Vec8.splat, simd.Vec8.add,
    simd.Vec8.and, simd.Vec8.shr52]


attribute [local irreducible] halfSum productColumns

private theorem lanes_read {T : Type} [Inhabited T] {w : Usize} (f : Fin w.val → T)
    (l : Nat) (hl : l < w.val) : (simd.lanes w f)[l]! = f ⟨l,hl⟩ := by
  have h : l < (List.ofFn f).length := by simpa
  rw [simd.lanes, Array.getElem!_Nat_eq, Array.from_val, getElem!_pos _ l h, List.getElem_ofFn]

private theorem addVec_val {w : Usize} (a b : Array U64 w) (l : Nat) (hl : l < w.val)
    (h : a[l]!.val + b[l]!.val < 2^64) :
    (addVec a b)[l]!.val = a[l]!.val + b[l]!.val := by
  rw [addVec, simd.zipLanes, lanes_read _ l hl, U64.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (by simpa only [UScalar.size_def, UScalarTy.U64_numBits_eq] using h)

private theorem maskVec_val {w : Usize} (a : Array U64 w) (l : Nat) (hl : l < w.val) :
    (maskVec a)[l]!.val = a[l]!.val % B := by
  rw [maskVec, simd.zipLanes, lanes_read _ l hl, Solidus416Core.FieldProofs.read_repeat _ l hl]
  change a[l]!.val &&& (2^52-1) = a[l]!.val % 2^52
  exact Nat.and_two_pow_sub_one_eq_mod ..

private theorem shiftVec_val {w : Usize} (a : Array U64 w) (l : Nat) (hl : l < w.val) :
    (shiftVec a)[l]!.val = a[l]!.val / B := by
  rw [shiftVec, simd.mapLanes, lanes_read _ l hl]
  exact Solidus416Core.FieldProofs.shifted_val _ 52

private def halfDigit {w : Usize} (x : Array (Array U64 w) 4#usize) (l j : Nat) : Nat :=
  (x[j]!)[l]!.val

private theorem halfRun_zero {w : Usize} (a : Packed w) :
    halfRun a 0 = (Array.repeat 4#usize (Array.repeat w 0#u64), Array.repeat w 0#u64) := rfl

private theorem halfRun_next {w : Usize} (a : Packed w) (i : Nat) :
    halfRun a (i+1) = halfStep a (halfRun a i) i := by
  simp only [halfRun, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

attribute [local irreducible] halfRun

private theorem halves_bound_mass {w : Usize} (a : Packed w) (ha : FieldProofs.Valid a) :
    ∀ l < w.val,
      (∀ j < 4, halfDigit (halfSum a).1 l j < B) ∧ (halfSum a).2[l]!.val ≤ 1 ∧
      value (halfDigit (halfSum a).1 l) 4 + B^4*(halfSum a).2[l]!.val =
        value (laneDigit a l) 4 + value (fun j => laneDigit a l (j+4)) 4 := by
  intro l hl
  unfold halfDigit
  let source (j : Nat) := laneDigit a l j + laneDigit a l (j+4)
  have inv (i : Nat) (hi : i ≤ 4) :
      (∀ j < i, ((halfRun a i).1[j]!)[l]!.val = FieldArithmetic.digit source j) ∧
      (halfRun a i).2[l]!.val = FieldArithmetic.carry source i ∧ (halfRun a i).2[l]!.val ≤ 1 := by
    induction i with
    | zero =>
      have ez : (halfRun a 0).2[l]! = 0#u64 := by
        rw [halfRun_zero]
        exact Solidus416Core.FieldProofs.read_repeat _ l hl
      exact ⟨fun _ hj => (Nat.not_lt_zero _ hj).elim, by rw [ez]; rfl, by rw [ez]; decide⟩
    | succ i ih =>
      obtain ⟨hds,hcs,hcb⟩ := ih (by omega)
      have e := halfRun_next a i
      let wide := addVec (addVec a[i]! a[i+4]!) (halfRun a i).2
      have h₁ := ha l hl i (by omega)
      have h₂ := ha l hl (i+4) (by omega)
      have hsum : (addVec a[i]! a[i+4]!)[l]!.val = source i := by
        apply addVec_val _ _ l hl
        change laneDigit a l i + laneDigit a l (i+4) < 2^64
        simp only [B, Nat.reducePow] at h₁ h₂
        omega
      have hw : wide[l]!.val = source i + (halfRun a i).2[l]!.val := by
        unfold wide
        rw [addVec_val _ _ l hl, hsum]
        rw [hsum]
        dsimp only [source]
        simp only [B, Nat.reducePow] at h₁ h₂
        omega
      have hs : (halfRun a (i+1)).2[l]!.val =
          (source i + (halfRun a i).2[l]!.val) / B := by
        rw [e]
        change (shiftVec wide)[l]!.val = _
        rw [shiftVec_val _ l hl, hw]
      refine ⟨?_, by rw [hs, hcs, FieldArithmetic.carry], ?_⟩
      · intro j hj
        rw [e]
        change (((halfRun a i).1.set (usize i) (maskVec wide))[j]!)[l]!.val = _
        have hv := usize_val i (by omega)
        by_cases he : j = i
        · subst j
          rw [Solidus416Core.FieldProofs.read_set (n := 4#usize) _ _ _ i hv (show i < 4 by omega),
            maskVec_val _ l hl, hw, hcs]
          rfl
        · rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega : (usize i).val ≠ j)]
          exact hds j (by omega)
      · rw [hs]
        have hb : source i + (halfRun a i).2[l]!.val < 2*B := by
          dsimp only [source]
          simp only [B, Nat.reducePow, Nat.reduceMul] at *
          omega
        exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide : 0 < B)).2 hb)
  have fin := inv 4 (by decide)
  simp only [halfSum]
  refine ⟨fun j hj => ?_, fin.2.2, ?_⟩
  · rw [fin.1 j hj]
    exact FieldArithmetic.digit_lt _ _
  · rw [FieldArithmetic.value_congr fin.1, fin.2.1, FieldArithmetic.carry_mass]
    exact FieldArithmetic.value_add _ _ _


/-! ### Karatsuba assembly in packed words -/

private def andVec {w : Usize} : Array U64 w → Array U64 w → Array U64 w :=
  simd.zipLanes (· &&& ·)

private def subVec {w : Usize} : Array U64 w → Array U64 w → Array U64 w :=
  simd.zipLanes U64.wrapping_sub

private def maskBit {w : Usize} : Array U64 w → Array U64 w :=
  simd.mapLanes (U64.wrapping_sub 0#u64)

private def correctedWord {w : Usize} (s a b : Array U64 w) (ma mb : Array U64 w) :
    Array U64 w :=
  addVec (addVec s (andVec ma b)) (andVec mb a)

private def correctionStep {w : Usize} (sa sb : Array (Array U64 w) 4#usize)
    (ca cb : Array U64 w) (out : Packed w) (i : Nat) : Packed w :=
  out.set (usize (i+4)) (correctedWord out[i+4]! sa[i]! sb[i]! (maskBit ca) (maskBit cb))

private def correction {w : Usize} (s : Packed w) (sa sb : Array (Array U64 w) 4#usize)
    (ca cb : Array U64 w) : Packed w :=
  (List.range 4).foldl (correctionStep sa sb ca cb) s

private def bias (i : Nat) : U64 :=
  UScalar.wrapping_mul 16#u64 FieldProofs.modulusWords[i]!

private theorem bias_fits (i : Nat) (hi : i < 8) :
    (16#u64 : U64).val * FieldProofs.modulusWords[i]!.val < 2^UScalarTy.U64.numBits := by
  rw [FieldProofs.modulus_read i hi]
  change 16 * FieldArithmetic.modulusDigit i < 2^64
  unfold FieldArithmetic.modulusDigit
  split <;> decide

private theorem bias_ok (i : Nat) (hi : i < 8) :
    16#u64 * FieldProofs.modulusWords[i]! = ok (bias i) := by
  have h := bias_fits i hi
  rw [Solidus416Core.FieldProofs.mul_ok _ _ h, bias,
    Solidus416Core.FieldProofs.wrapping_mul_exact _ _ h]

private theorem bias_val (i : Nat) (hi : i < 8) :
    (bias i).val = 16 * FieldArithmetic.modulusDigit i := by
  unfold bias
  rw [Solidus416Core.FieldProofs.wrapping_mul_exact _ _ (bias_fits i hi)]
  change 16 * FieldProofs.modulusWords[i]!.val = _
  rw [FieldProofs.modulus_read i hi]

private def lowerWord {w : Usize} (a b s : Packed w) (i : Nat) : Array U64 w :=
  subVec (addVec (addVec (addVec (Array.repeat w (bias i)) a[i]!) b[i]!) s[i+4]!) a[i+4]!

private def upperWord {w : Usize} (a b s : Packed w) (i : Nat) : Array U64 w :=
  subVec (addVec (addVec (addVec (Array.repeat w (bias (i+4))) b[i+4]!) s[i]!) s[i+4]!) a[i]!

private def assemble {w : Usize} (a b s : Packed w) : Packed w :=
  (List.range 4).foldl (fun out i =>
    (out.set (usize i) (lowerWord a b s i)).set (usize (i+4)) (upperWord a b s i)) (zeros w)

private def foldCross {w : Usize} (a : Packed w) (ca cb : Array U64 w) : Packed w :=
  let c := andVec ca cb
  (a.set 0#usize (addVec a[0]! c)).set 4#usize (addVec a[4]! (addVec c c))

private def reductionInput {w : Usize} (a b s : Packed w) (sa sb : Array (Array U64 w) 4#usize)
    (ca cb : Array U64 w) : Packed w :=
  foldCross (assemble a b (correction s sa sb ca cb)) ca cb

private theorem foldCross_run {w : Usize} (a : Packed w) (ca cb : Array U64 w)
    (reduce : Packed w → Result (Packed w)) :
    (do
      let x ← a.index_usize 0#usize
      let d ← a.update 0#usize (addVec x (andVec ca cb))
      let y ← d.index_usize 4#usize
      let e ← d.update 4#usize (addVec y (addVec (andVec ca cb) (andVec ca cb)))
      reduce e) = reduce (foldCross a ca cb) := by
  let c := andVec ca cb
  let upd := a.set 0#usize (addVec a[0]! c)
  have rd : upd[(4#usize : Usize).val]! = a[4]! :=
    Array.getElem!_Nat_set_ne a 0#usize 4 (addVec a[0]! c) (by decide)
  simp only [index_ok a 0#usize (by decide), bind_ok, update_ok a 0#usize _ (by decide)]
  change (do
    let y ← upd.index_usize 4#usize
    let e ← upd.update 4#usize (addVec y (addVec c c))
    reduce e) = _
  simp only [Aeneas.Std.bind_tc_eq, index_ok upd 4#usize (by decide), bind_ok, rd, update_ok upd 4#usize _ (by decide)]
  rfl

local macro "karatsuba_schedule" "[" low:term "," high:term "," sum:term "," sa:term "," sb:term ","
    ca:term "," cb:term "," width:term "," run:ident "," scan0:ident "," body0:ident ","
    scan1:ident "," body1:ident "," reduce:term "," mask:ident "," add:ident "," sub:ident ","
    andOp:ident "," zero:ident "," splat:ident "]" : tactic =>
  `(tactic| (
    have h0 :
        $scan0 $sum $sa $sb (maskBit $ca) (maskBit $cb) (usize 0) =
          ok (correction $sum $sa $sb $ca $cb) := by
      unfold $scan0 correction
      rw [← show List.range' 0 (4-0) = List.range 4 by decide]
      refine run_range (fun (out,i) => $body0 $sa $sb (maskBit $ca) (maskBit $cb) out i)
        (fun out i => (out,i)) id
        (correctionStep $sa $sb $ca $cb)
        4 ?_ ?_ $sum 0 (by decide)
      · intro out i hi
        have h₁ : i < (4#usize : Usize).val := hi
        have h₂ : i+4 < (8#usize : Usize).val := by change i+4 < 8; omega
        have hl := (usize_lt i 4 (by omega) (by decide)).2 hi
        have eq4 : usize 4 = 4#usize := by decide
        unfold $body0 $add $andOp correctionStep correctedWord addVec andVec
        simp only [hl, ite_true, ← eq4, usize_add i 4 (by omega), usize_next i (by omega),
          usize_read $sa i (by omega) h₁, usize_read $sb i (by omega) h₁,
          usize_read out (i+4) (by omega) h₂, usize_write out (i+4) _ (by omega) h₂, bind_ok]
      · intro out
        have he : ¬ usize 4 < 4#usize := by rw [usize_lt4 4 (by decide)]; decide
        unfold $body0
        simp only [he, ite_false, id]
    have h1 (s : Packed $width) : $scan1 $low $high s (usize 0) (zeros $width) =
        ok (assemble $low $high s) := by
      unfold $scan1 assemble
      rw [← show List.range' 0 (4-0) = List.range 4 by decide]
      refine run_range (fun (i,out) => $body1 $low $high s i out)
        (fun out i => (i,out)) id
        (fun out i => (out.set (usize i) (lowerWord $low $high s i)).set
          (usize (i+4)) (upperWord $low $high s i)) 4 ?_ ?_ (zeros $width) 0 (by decide)
      · intro out i hi
        have h₁ : i < (8#usize : Usize).val := by change i < 8; omega
        have h₂ : i+4 < (8#usize : Usize).val := by change i+4 < 8; omega
        have hl := (usize_lt i 4 (by omega) (by decide)).2 hi
        have eq4 : usize 4 = 4#usize := by decide
        unfold $body1 $splat $add $sub lowerWord upperWord addVec subVec
        simp only [hl, ite_true, ← eq4, usize_add i 4 (by omega), usize_next i (by omega),
          FieldProofs.modulus_ok, usize_read FieldProofs.modulusWords i (by omega) h₁,
          usize_read FieldProofs.modulusWords (i+4) (by omega) h₂, bias_ok i h₁, bias_ok (i+4) h₂,
          usize_read $low i (by omega) h₁, usize_read $low (i+4) (by omega) h₂,
          usize_read $high i (by omega) h₁, usize_read $high (i+4) (by omega) h₂,
          usize_read s i (by omega) h₁, usize_read s (i+4) (by omega) h₂,
          usize_write _ i _ (by omega) h₁, usize_write _ (i+4) _ (by omega) h₂, bind_ok]
      · intro out
        have he : ¬ usize 4 < 4#usize := by rw [usize_lt4 4 (by decide)]; decide
        unfold $body1
        simp only [he, ite_false, id]
    unfold $run $mask $zero $splat $add $andOp
    rw [← usize_zero]
    unfold maskBit at h0
    unfold zeros at h1
    simp only [bind_ok, h0, h1]
    exact foldCross_run (assemble $low $high (correction $sum $sa $sb $ca $cb))
      $ca $cb $reduce))

private theorem fe4_karatsuba_schedule (a b s : field.Fe4) (sa sb : Array simd.Vec4 4#usize)
    (ca cb : simd.Vec4) :
    field.Fe4.karatsuba_reduce a b s sa sb ca cb =
      field.Fe4.carry_reduce_u64 (reductionInput a b s sa sb ca cb) := by
  karatsuba_schedule [a, b, s, sa, sb, ca, cb, 4#usize, field.Fe4.karatsuba_reduce,
    field.Fe4.karatsuba_reduce_loop0, field.Fe4.karatsuba_reduce_loop0.body,
    field.Fe4.karatsuba_reduce_loop1, field.Fe4.karatsuba_reduce_loop1.body,
    field.Fe4.carry_reduce_u64, simd.Vec4.mask_from_bit, simd.Vec4.add, simd.Vec4.sub,
    simd.Vec4.and, simd.Vec4.ZERO, simd.Vec4.splat]

private theorem fe8_karatsuba_schedule (a b s : field.Fe8) (sa sb : Array simd.Vec8 4#usize)
    (ca cb : simd.Vec8) :
    field.Fe8.karatsuba_reduce a b s sa sb ca cb =
      field.Fe8.carry_reduce_u64 (reductionInput a b s sa sb ca cb) := by
  karatsuba_schedule [a, b, s, sa, sb, ca, cb, 8#usize, field.Fe8.karatsuba_reduce,
    field.Fe8.karatsuba_reduce_loop0, field.Fe8.karatsuba_reduce_loop0.body,
    field.Fe8.karatsuba_reduce_loop1, field.Fe8.karatsuba_reduce_loop1.body,
    field.Fe8.carry_reduce_u64, simd.Vec8.mask_from_bit, simd.Vec8.add, simd.Vec8.sub,
    simd.Vec8.and, simd.Vec8.ZERO, simd.Vec8.splat]


attribute [local irreducible] correction correctionStep assemble

private theorem fold_observe {S T : Type} (step : S → Nat → S) (read : S → T)
    (i : Nat) (target : T) (items : List Nat) (out : S)
    (h : ∀ j ∈ items, ∀ s, read (step s j) = if j = i then target else read s) :
    read (items.foldl step out) = if i ∈ items then target else read out := by
  induction items generalizing out with
  | nil => simp
  | cons j items ih =>
    rw [List.foldl_cons, ih _ (fun k hk => h k (List.mem_cons_of_mem _ hk)), h j (by simp)]
    by_cases e : j = i
    · subst j
      simp
    · simp only [List.mem_cons, Ne.symm e, false_or, ite_eq_right e]

private theorem set_usize_read {T : Type} [Inhabited T] {n : Usize} (a : Array T n)
    (i j : Nat) (x : T) (hi : i ≤ 16) (hj : j < n.val) :
    (a.set (usize i) x)[j]! = if i = j then x else a[j]! := by
  have hv := usize_val i hi
  by_cases e : i = j
  · rw [ite_eq_left e, Solidus416Core.FieldProofs.read_set a _ x j (hv.trans e) hj]
  · rw [ite_eq_right e, Array.getElem!_Nat_set_ne _ _ _ _ (by rwa [hv])]

private theorem correction_read {w : Usize} (s : Packed w) (sa sb : Array (Array U64 w) 4#usize)
    (ca cb : Array U64 w) (i : Nat) (hi : i < 4) :
    (correction s sa sb ca cb)[i]! = s[i]! ∧
      (correction s sa sb ca cb)[i+4]! =
        correctedWord s[i+4]! sa[i]! sb[i]! (maskBit ca) (maskBit cb) := by
  have preserved (out : Packed w) (li : List Nat) (h : ∀ j ∈ li, j < 4) :
      (li.foldl (correctionStep sa sb ca cb) out)[i]! = out[i]! := by
    induction li generalizing out with
    | nil => rfl
    | cons j li ih =>
      have hj := h j (by simp)
      rw [List.foldl_cons, ih _ (fun k hk => h k (List.mem_cons_of_mem _ hk))]
      unfold correctionStep
      rw [set_usize_read _ _ _ _ (by omega) (show i < 8 by omega),
        ite_eq_right (by omega : j+4 ≠ i)]

  have writes (li : List Nat) (out : Packed w) (hr : ∀ j ∈ li, j < 4) :
      li.Nodup → (li.foldl (correctionStep sa sb ca cb) out)[i+4]! =
        if i ∈ li then correctedWord out[i+4]! sa[i]! sb[i]! (maskBit ca) (maskBit cb)
        else out[i+4]! := by
    induction li generalizing out with
    | nil => simp
    | cons j li ih =>
      intro hn
      obtain ⟨hnHead,hnTail⟩ := List.nodup_cons.mp hn
      have hj := hr j (by simp)
      rw [List.foldl_cons, ih (correctionStep sa sb ca cb out j) (fun k hk => hr k (List.mem_cons_of_mem _ hk)) hnTail]
      have readStep : (correctionStep sa sb ca cb out j)[i+4]! = if j = i then
          correctedWord out[i+4]! sa[i]! sb[i]! (maskBit ca) (maskBit cb) else out[i+4]! := by
        unfold correctionStep
        rw [set_usize_read _ _ _ _ (by omega) (show i+4 < 8 by omega)]
        by_cases e : j = i
        · subst j
          simp only [ite_true, eq_self]
        · rw [ite_eq_right (by omega : j+4 ≠ i+4), ite_eq_right e]
      -- The range writes each index once, so the step never reads an updated word.
      by_cases e : j = i
      · subst j
        simp only [readStep, eq_self, ite_true, hnHead, ite_false, List.mem_cons, true_or]
      · simp only [readStep, e, Ne.symm e, ite_false, List.mem_cons, false_or]
  unfold correction
  constructor
  · exact preserved s (List.range 4) (fun j hj => List.mem_range.mp hj)
  · calc
      _ = if i ∈ List.range 4 then correctedWord s[i+4]! sa[i]! sb[i]! (maskBit ca) (maskBit cb)
          else s[i+4]! := writes (List.range 4) s (fun j hj => List.mem_range.mp hj) List.nodup_range
      _ = _ := ite_eq_left (List.mem_range.mpr hi)




private theorem assemble_read {w : Usize} (a b s : Packed w) (i : Nat) (hi : i < 4) :
    (assemble a b s)[i]! = lowerWord a b s i ∧
    (assemble a b s)[i+4]! = upperWord a b s i := by
  unfold assemble
  let step := fun (out : Packed w) j =>
    (out.set (usize j) (lowerWord a b s j)).set (usize (j+4)) (upperWord a b s j)
  have hmem : i ∈ List.range 4 := List.mem_range.mpr hi
  constructor
  · rw [fold_observe step (fun x => x[i]!) i (lowerWord a b s i) _ _]
    · exact ite_eq_left hmem
    · intro j hj out
      have hj' := List.mem_range.mp hj
      unfold step
      rw [set_usize_read _ _ _ _ (by omega) (show i < 8 by omega),
        ite_eq_right (by omega : j+4 ≠ i),
        set_usize_read _ _ _ _ (by omega) (show i < 8 by omega)]
      by_cases e : j = i
      · subst j
        rfl
      · rw [ite_eq_right e, ite_eq_right e]
  · rw [fold_observe step (fun x => x[i+4]!) i (upperWord a b s i) _ _]
    · exact ite_eq_left hmem
    · intro j hj out
      have hj' := List.mem_range.mp hj
      unfold step
      rw [set_usize_read _ _ _ _ (by omega) (show i+4 < 8 by omega)]
      by_cases e : j = i
      · subst j
        simp only [eq_self, ite_true]
      · rw [ite_eq_right (by omega : j+4 ≠ i+4),
          set_usize_read _ _ _ _ (by omega) (show i+4 < 8 by omega),
          ite_eq_right (by omega : j ≠ i+4), ite_eq_right e]

private theorem masked_val {w : Usize} (a b : Array U64 w) (l : Nat) (hl : l < w.val)
    (ha : a[l]!.val ≤ 1) :
    (andVec (maskBit a) b)[l]!.val = a[l]!.val * b[l]!.val := by
  have e : a[l]! = 0#u64 ∨ a[l]! = 1#u64 :=
    (show a[l]!.val = 0 ∨ a[l]!.val = 1 by omega).imp UScalar.eq_of_val_eq UScalar.eq_of_val_eq
  rw [andVec, simd.zipLanes, lanes_read _ l hl, maskBit, simd.mapLanes, lanes_read _ l hl]
  rcases e with e | e
  · rw [e]
    change (0 &&& b[l]!.val) = 0 * b[l]!.val
    simp only [Nat.zero_and, Nat.zero_mul]
  · rw [e]
    change (2^64-1) &&& b[l]!.val = 1 * b[l]!.val
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show b[l]!.val < 2^64 from (b[l]!).bv.isLt), Nat.one_mul]

private theorem bit_product {w : Usize} (a b : Array U64 w) (l : Nat) (hl : l < w.val)
    (ha : a[l]!.val ≤ 1) (hb : b[l]!.val ≤ 1) :
    (andVec a b)[l]!.val = a[l]!.val * b[l]!.val := by
  rw [andVec, simd.zipLanes, lanes_read _ l hl]
  change a[l]!.val &&& b[l]!.val = a[l]!.val * b[l]!.val
  rcases (show a[l]!.val = 0 ∨ a[l]!.val = 1 by omega) with h | h <;>
    rcases (show b[l]!.val = 0 ∨ b[l]!.val = 1 by omega) with z | z <;> rw [h,z] <;> decide

private theorem subVec_val {w : Usize} (a b : Array U64 w) (l : Nat) (hl : l < w.val)
    (h : b[l]!.val ≤ a[l]!.val) :
    (subVec a b)[l]!.val = a[l]!.val - b[l]!.val := by
  rw [subVec, simd.zipLanes, lanes_read _ l hl]
  exact Solidus416Core.FieldProofs.wrapping_sub_exact _ _ h

private theorem corrected_bounds {w : Usize}
    (s : Packed w) (sa sb : Array (Array U64 w) 4#usize) (ca cb : Array U64 w)
    (l : Nat) (hl : l < w.val) (i : Nat) (hi : i < 4)
    (hs : laneDigit s l (i+4) < 7*B) (ha : (sa[i]!)[l]!.val < B) (hb : (sb[i]!)[l]!.val < B)
    (hca : ca[l]!.val ≤ 1) (hcb : cb[l]!.val ≤ 1) :
    laneDigit (correction s sa sb ca cb) l (i+4) =
        laneDigit s l (i+4) + ca[l]!.val*(sb[i]!)[l]!.val + cb[l]!.val*(sa[i]!)[l]!.val ∧
      laneDigit (correction s sa sb ca cb) l (i+4) < 9*B := by
  have h₁ := masked_val ca sb[i]! l hl hca
  have h₂ := masked_val cb sa[i]! l hl hcb
  have h₃ := Nat.mul_le_mul_right (sb[i]!)[l]!.val hca
  have h₄ := Nat.mul_le_mul_right (sa[i]!)[l]!.val hcb
  simp only [Nat.one_mul] at h₃ h₄
  have lower :
      (addVec s[i+4]! (andVec (maskBit ca) sb[i]!))[l]!.val =
        laneDigit s l (i+4) + ca[l]!.val*(sb[i]!)[l]!.val := by
    rw [addVec_val _ _ l hl, h₁]
    · rfl
    rw [h₁]
    change laneDigit s l (i+4) + ca[l]!.val*(sb[i]!)[l]!.val < 2^64
    simp only [B, Nat.reducePow, Nat.reduceMul] at *
    omega
  have eq : laneDigit (correction s sa sb ca cb) l (i+4) =
      laneDigit s l (i+4) + ca[l]!.val*(sb[i]!)[l]!.val + cb[l]!.val*(sa[i]!)[l]!.val := by
    unfold laneDigit
    rw [(correction_read s sa sb ca cb i hi).2]
    unfold correctedWord
    rw [addVec_val _ _ l hl, h₂, lower]
    · rfl
    rw [h₂, lower]
    simp only [B, Nat.reducePow, Nat.reduceMul] at *
    omega
  refine ⟨eq, ?_⟩
  rw [eq]
  simp only [B, Nat.reducePow, Nat.reduceMul] at *
  omega


private def digit52 (w : Usize) (a : Array (Array U64 w) 4#usize) (l i : Nat) : Nat :=
  (a[i]!)[l]!.val

private def loColumn (a b s : Nat → Nat) (i : Nat) : Nat :=
  16 * FieldArithmetic.modulusDigit i + a i + b i + s (i+4) - a (i+4)

private def hiColumn (a b s : Nat → Nat) (i : Nat) : Nat :=
  16 * FieldArithmetic.modulusDigit (i+4) + b (i+4) + s i + s (i+4) - a i

private theorem add_three {w : Usize} (a b c d : Array U64 w) (l : Nat) (hl : l < w.val)
    (h : a[l]!.val + b[l]!.val + c[l]!.val + d[l]!.val < 2^64) :
    (addVec (addVec (addVec a b) c) d)[l]!.val =
      a[l]!.val + b[l]!.val + c[l]!.val + d[l]!.val := by
  have h₁ := addVec_val a b l hl (by omega)
  have h₂ := addVec_val (addVec a b) c l hl (by rw [h₁]; omega)
  rw [addVec_val _ _ l hl, h₂, h₁]
  rw [h₂, h₁]
  exact h

private theorem assemble_spec {w : Usize} (a b s : Packed w) (l : Nat) (hl : l < w.val)
    (ha : ∀ i < 8, laneDigit a l i < 7*B) (hb : ∀ i < 8, laneDigit b l i < 7*B)
    (hs : ∀ i < 4, laneDigit s l i < 7*B) (ht : ∀ i < 4, laneDigit s l (i+4) < 9*B)
    (i : Nat) (hi : i < 4) (c : Nat) (hc : c ≤ 1) :
    laneDigit (assemble a b s) l i = loColumn (laneDigit a l) (laneDigit b l) (laneDigit s l) i ∧
    laneDigit (assemble a b s) l (i+4) = hiColumn (laneDigit a l) (laneDigit b l) (laneDigit s l) i ∧
    laneDigit (assemble a b s) l i + c < 44*B ∧ laneDigit (assemble a b s) l (i+4) + 2*c < 44*B := by
  obtain ⟨bl,bh,rl,rh,br⟩ := FieldArithmetic.karatsuba_column_bounds _ _ _ ha hb hs ht i hi c hc
  obtain ⟨loRead,hiRead⟩ := assemble_read a b s i hi
  have vl :
      (addVec (addVec (addVec (Array.repeat w (bias i)) a[i]!) b[i]!) s[i+4]!)[l]!.val =
        16 * FieldArithmetic.modulusDigit i + laneDigit a l i + laneDigit b l i +
          laneDigit s l (i+4) := by
    rw [add_three _ _ _ _ l hl, Solidus416Core.FieldProofs.read_repeat _ l hl, bias_val i (by omega)]
    · rfl
    rw [Solidus416Core.FieldProofs.read_repeat _ l hl, bias_val i (by omega)]
    change 16 * FieldArithmetic.modulusDigit i + laneDigit a l i + laneDigit b l i +
      laneDigit s l (i+4) < 2^64
    omega
  have vh :
      (addVec (addVec (addVec (Array.repeat w (bias (i+4))) b[i+4]!) s[i]!) s[i+4]!)[l]!.val =
        16 * FieldArithmetic.modulusDigit (i+4) + laneDigit b l (i+4) + laneDigit s l i +
          laneDigit s l (i+4) := by
    rw [add_three _ _ _ _ l hl, Solidus416Core.FieldProofs.read_repeat _ l hl, bias_val _ (by omega)]
    · rfl
    rw [Solidus416Core.FieldProofs.read_repeat _ l hl, bias_val _ (by omega)]
    change 16 * FieldArithmetic.modulusDigit (i+4) + laneDigit b l (i+4) + laneDigit s l i +
      laneDigit s l (i+4) < 2^64
    omega
  have e₁ : laneDigit (assemble a b s) l i =
      loColumn (laneDigit a l) (laneDigit b l) (laneDigit s l) i := by
    unfold laneDigit
    rw [loRead]
    unfold lowerWord
    rw [subVec_val _ _ l hl, vl]
    · rfl
    · rw [vl]
      exact bl
  have e₂ : laneDigit (assemble a b s) l (i+4) =
      hiColumn (laneDigit a l) (laneDigit b l) (laneDigit s l) i := by
    unfold laneDigit
    rw [hiRead]
    unfold upperWord
    rw [subVec_val _ _ l hl, vh]
    · rfl
    · rw [vh]
      exact bh
  refine ⟨e₁,e₂,?_,?_⟩
  · rw [e₁, loColumn]
    omega
  · rw [e₂, hiColumn]
    omega

private theorem cross_read {w : Usize} (a : Packed w) (ca cb : Array U64 w)
    (l : Nat) (hl : l < w.val) (i : Nat) (hi : i < 8)
    (hca : ca[l]!.val ≤ 1) (hcb : cb[l]!.val ≤ 1)
    (hb : ∀ j < 8, laneDigit a l j < 44*B) :
    laneDigit (foldCross a ca cb) l i =
      laneDigit a l i + (if i = 0 then ca[l]!.val*cb[l]!.val
        else if i = 4 then 2*(ca[l]!.val*cb[l]!.val) else 0) := by
  let c := andVec ca cb
  have cv : c[l]!.val = ca[l]!.val * cb[l]!.val := bit_product ca cb l hl hca hcb
  have hcv : c[l]!.val ≤ 1 := cv.symm ▸ (Nat.mul_le_mul hca hcb)
  have cs : (addVec c c)[l]!.val = 2 * c[l]!.val := by
    rw [addVec_val c c l hl (by omega)]
    omega
  by_cases hz : i = 0
  · subst i
    unfold laneDigit foldCross
    rw [Array.getElem!_Nat_set_ne _ _ _ _ (by decide),
      Solidus416Core.FieldProofs.read_set (n := 8#usize) _ 0#usize _ 0 rfl (by decide),
      ite_eq_left rfl]
    change (addVec a[0]! c)[l]!.val = laneDigit a l 0 + ca[l]!.val*cb[l]!.val
    rw [addVec_val _ _ l hl, cv]
    · rfl
    have h := hb 0 (by decide)
    change laneDigit a l 0 + c[l]!.val < 2^64
    simp only [B, Nat.reducePow, Nat.reduceMul] at h
    omega
  · by_cases hf : i = 4
    · subst i
      unfold laneDigit foldCross
      rw [Solidus416Core.FieldProofs.read_set (n := 8#usize) _ 4#usize _ 4 rfl (by decide),
        ite_eq_right hz, ite_eq_left rfl]
      change (addVec a[4]! (addVec c c))[l]!.val = laneDigit a l 4 + 2*(ca[l]!.val*cb[l]!.val)
      rw [addVec_val _ _ l hl, cs, cv]
      · rfl
      have h := hb 4 (by decide)
      change laneDigit a l 4 + (addVec c c)[l]!.val < 2^64
      rw [cs]
      simp only [B, Nat.reducePow, Nat.reduceMul] at h
      omega
    · unfold laneDigit foldCross
      rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hf),
        Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hz), ite_eq_right hz, ite_eq_right hf, Nat.add_zero]


private theorem reduction_correct {w : Usize} (a b : Packed w) (ha : FieldProofs.Valid a)
    (hb : FieldProofs.Valid b) (low high sum : Packed w)
    (hlow : ∀ l < w.val, ∀ i < 8, laneDigit low l i < 7*B)
    (hhigh : ∀ l < w.val, ∀ i < 8, laneDigit high l i < 7*B)
    (hsum : ∀ l < w.val, ∀ i < 8, laneDigit sum l i < 7*B)
    (elow : ∀ l < w.val, value (laneDigit low l) 8 = value (laneDigit a l) 4 * value (laneDigit b l) 4)
    (ehigh : ∀ l < w.val, value (laneDigit high l) 8 =
      value (fun i => laneDigit a l (i+4)) 4 * value (fun i => laneDigit b l (i+4)) 4)
    (esum : ∀ l < w.val, value (laneDigit sum l) 8 =
      value (digit52 w (halfSum a).1 l) 4 * value (digit52 w (halfSum b).1 l) 4) :
    let out := reductionInput low high sum (halfSum a).1 (halfSum b).1 (halfSum a).2 (halfSum b).2
    (∀ l < w.val, ∀ i < 8, laneDigit out l i < 2^60) ∧
      ∀ l < w.val, FieldProofs.laneField out l = FieldProofs.laneField a l * FieldProofs.laneField b l := by
  dsimp only
  let sa := (halfSum a).1
  let sb := (halfSum b).1
  let ca := (halfSum a).2
  let cb := (halfSum b).2
  let corrected := correction sum sa sb ca cb
  let words := assemble low high corrected
  let out := foldCross words ca cb
  have lane (l : Nat) (hl : l < w.val) :
      (∀ i < 8, laneDigit out l i < 2^60) ∧
      FieldProofs.laneField out l = FieldProofs.laneField a l * FieldProofs.laneField b l := by
    obtain ⟨ba,hca,ea⟩ := halves_bound_mass a ha l hl
    obtain ⟨bb,hcb,eb⟩ := halves_bound_mass b hb l hl
    let q := ca[l]!.val*cb[l]!.val
    have hq : q ≤ 1 := Nat.mul_le_mul hca hcb
    have lo (i : Nat) (hi : i < 4) : laneDigit corrected l i = laneDigit sum l i := by
      unfold laneDigit
      exact congrArg (fun (x : Array U64 w) => x[l]!.val) (correction_read sum sa sb ca cb i hi).1
    have hi' (i : Nat) (hi : i < 4) :=
      corrected_bounds sum sa sb ca cb l hl i hi (hsum l hl (i+4) (by omega))
        (ba i hi) (bb i hi) hca hcb
    have cols (i : Nat) (hi : i < 4) := assemble_spec low high corrected l hl
      (hlow l hl) (hhigh l hl)
      (fun j hj => (lo j hj).symm ▸ hsum l hl j (by omega))
      (fun j hj => (hi' j hj).2) i hi q hq
    have wbound (i : Nat) (hi : i < 8) : laneDigit words l i < 44*B := by
      by_cases e : i < 4
      · have h : laneDigit words l i + q < 44*B := (cols i e).2.2.1
        exact (Nat.le_add_right ..).trans_lt h
      · obtain ⟨j,hj,hj'⟩ : ∃ j < 4, i = j+4 := ⟨i-4, by omega, by omega⟩
        rw [hj']
        have h : laneDigit words l (j+4) + 2*q < 44*B := (cols j hj).2.2.2
        exact (Nat.le_add_right ..).trans_lt h
    have folds (i : Nat) (hi : i < 8) :
        laneDigit out l i = laneDigit words l i +
          (if i = 0 then q else if i = 4 then 2*q else 0) :=
      cross_read words ca cb l hl i hi hca hcb wbound
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [folds i hi]
      have h := wbound i hi
      change laneDigit words l i + (if i = 0 then q else if i = 4 then 2*q else 0) < 2^60
      simp only [B, Nat.reducePow, Nat.reduceMul] at h
      split <;> (try split) <;> omega
    · unfold FieldProofs.laneField
      rw [FieldArithmetic.value_split (laneDigit a l), FieldArithmetic.value_split (laneDigit b l)]
      apply FieldArithmetic.karatsuba_residue (laneDigit out l) (laneDigit low l)
        (laneDigit high l) (laneDigit corrected l) q
      · apply FieldArithmetic.karatsuba_mass
        · intro i hi
          have word : laneDigit words l i = loColumn (laneDigit low l) (laneDigit high l)
              (laneDigit corrected l) i := (cols i hi).1
          rw [folds i (by omega), word, loColumn, ite_eq_right (by omega : i ≠ 4)]
          have h := FieldArithmetic.karatsuba_column_bounds (laneDigit low l) (laneDigit high l)
            (laneDigit corrected l) (hlow l hl) (hhigh l hl)
            (fun j hj => (lo j hj).symm ▸ hsum l hl j (by omega))
            (fun j hj => (hi' j hj).2) i hi q hq
          have hn := h.1
          omega
        · intro i hi
          have word : laneDigit words l (i+4) = hiColumn (laneDigit low l) (laneDigit high l)
              (laneDigit corrected l) i := (cols i hi).2.1
          rw [folds (i+4) (by omega), word, hiColumn,
            ite_eq_right (by omega : i+4 ≠ 0)]
          have h := FieldArithmetic.karatsuba_column_bounds (laneDigit low l) (laneDigit high l)
            (laneDigit corrected l) (hlow l hl) (hhigh l hl)
            (fun j hj => (lo j hj).symm ▸ hsum l hl j (by omega))
            (fun j hj => (hi' j hj).2) i hi q hq
          have hn := h.2.1
          by_cases hz : i = 0
          · subst i
            simp only [↓reduceIte]
            omega
          · rw [ite_eq_right (show i+4 ≠ 4 by omega), ite_eq_right hz]
            omega
      · exact elow l hl
      · exact ehigh l hl
      · have mass : value (laneDigit corrected l) 8 = value (laneDigit sum l) 8 +
          B^4*(ca[l]!.val*value (digit52 w sb l) 4 + cb[l]!.val*value (digit52 w sa l) 4) := by
          rw [FieldArithmetic.value_split (laneDigit corrected l),
            FieldArithmetic.value_split (laneDigit sum l), FieldArithmetic.value_congr lo]
          have h : value (fun i => laneDigit corrected l (i+4)) 4 =
              value (fun i => laneDigit sum l (i+4)) 4 +
                value (digit52 w sb l) 4 * ca[l]!.val + value (digit52 w sa l) 4 * cb[l]!.val := by
            rw [FieldArithmetic.value_congr (b := fun i => laneDigit sum l (i+4) +
                digit52 w sb l i * ca[l]!.val + digit52 w sa l i * cb[l]!.val) (fun i hi => by
              rw [(hi' i hi).1]
              unfold digit52
              rw [Nat.mul_comm ca[l]!.val, Nat.mul_comm cb[l]!.val])]
            rw [FieldArithmetic.value_add, FieldArithmetic.value_add,
              FieldArithmetic.value_mul, FieldArithmetic.value_mul]
          rw [h]
          ring
        change value (laneDigit corrected l) 8 + B^8*q =
          (value (laneDigit a l) 4 + value (fun i => laneDigit a l (i+4)) 4) *
          (value (laneDigit b l) 4 + value (fun i => laneDigit b l (i+4)) 4)
        rw [mass, esum l hl, ← ea, ← eb]
        unfold digit52 halfDigit q sa sb ca cb
        ring
  exact ⟨fun l hl => (lane l hl).1, fun l hl => (lane l hl).2⟩


private theorem productInputs {w : Usize} (a b : Packed w)
    (ha : FieldProofs.Valid a) (hb : FieldProofs.Valid b) :
    let low := productColumns a b 0
    let high := productColumns a b 4
    let sum := productColumns (halfSum a).1 (halfSum b).1 0
    let out := reductionInput low high sum (halfSum a).1 (halfSum b).1 (halfSum a).2 (halfSum b).2
    (∀ l < w.val, ∀ i < 8, laneDigit out l i < 2^60) ∧
      ∀ l < w.val, FieldProofs.laneField out l = FieldProofs.laneField a l * FieldProofs.laneField b l := by
  have lo := product_columns_spec a b 0 (fun l hl i hi => by
    simpa only [Nat.zero_add, laneDigit] using ha l hl i (by omega : i < 8))
    (fun l hl i hi => by simpa only [Nat.zero_add, laneDigit] using hb l hl i (by omega : i < 8))
  have hi := product_columns_spec a b 4 (fun l hl i hi => ha l hl (4+i) (by omega))
    (fun l hl i hi => hb l hl (4+i) (by omega))
  have sum := product_columns_spec (halfSum a).1 (halfSum b).1 0
    (fun l hl i hi => by simpa only [Nat.zero_add, halfDigit] using (halves_bound_mass a ha l hl).1 i hi)
    (fun l hl i hi => by simpa only [Nat.zero_add, halfDigit] using (halves_bound_mass b hb l hl).1 i hi)
  dsimp only
  exact reduction_correct a b ha hb _ _ _ lo.1 hi.1 sum.1
    (fun l hl => by
      have el := lo.2 l hl
      simp only [Nat.zero_add] at el
      exact el)
    (fun l hl => by simpa only [Nat.add_comm 4, laneDigit] using hi.2 l hl)
    (by unfold digit52; simpa only [Nat.zero_add] using sum.2)

local macro "full_mul_proof" "[" lhs:term "," rhs:term "," ha:term "," hb:term ","
    run:ident "," halves:term "," product:term "," karatsuba:term "," reduce:term "]" :
    tactic =>
  `(tactic| (
    obtain ⟨bd, val⟩ := productInputs $lhs $rhs $ha $hb
    obtain ⟨r, ER, V, H⟩ := $reduce _ bd
    refine ⟨r, ?_, V, fun l hl => (H l hl).trans (val l hl)⟩
    have h₁ := $halves $lhs
    have h₂ := $halves $rhs
    have h₃ := $product $lhs $rhs 0 (by decide) (by decide)
    have h₄ := $product $lhs $rhs 4 (by decide) (by decide)
    have h₅ := $product (halfSum $lhs).1 (halfSum $rhs).1 0 (by decide) (by decide)
    have u4 : usize 4 = 4#usize := by decide
    rw [usize_zero] at h₃ h₅
    rw [u4] at h₄
    unfold $run
    simp only [h₁, h₂, h₃, h₄, h₅, bind_ok]
    have e := $karatsuba (productColumns $lhs $rhs 0) (productColumns $lhs $rhs 4)
      (productColumns (halfSum $lhs).1 (halfSum $rhs).1 0)
      (halfSum $lhs).1 (halfSum $rhs).1 (halfSum $lhs).2 (halfSum $rhs).2
    change Std.bind _ _ = _
    rw [h₅, bind_ok]
    exact e.trans ER))

theorem fe4_mul (a b : field.Fe4) (ha : FieldProofs.Valid a) (hb : FieldProofs.Valid b) :
    ∃ r, field.Fe4.mul a b = ok r ∧ FieldProofs.Valid r ∧
      ∀ l < 4, FieldProofs.laneField r l = FieldProofs.laneField a l * FieldProofs.laneField b l := by
  full_mul_proof [a, b, ha, hb, field.Fe4.mul, fe4_half_schedule, fe4_product_schedule,
    fe4_karatsuba_schedule, FieldProofs.fe4_carry_reduce]

theorem fe8_mul (a b : field.Fe8) (ha : FieldProofs.Valid a) (hb : FieldProofs.Valid b) :
    ∃ r, field.Fe8.mul a b = ok r ∧ FieldProofs.Valid r ∧
      ∀ l < 8, FieldProofs.laneField r l = FieldProofs.laneField a l * FieldProofs.laneField b l := by
  full_mul_proof [a, b, ha, hb, field.Fe8.mul, fe8_half_schedule, fe8_product_schedule,
    fe8_karatsuba_schedule, FieldProofs.fe8_carry_reduce]

/-! ### Squaring uses the off-diagonal terms twice and the diagonal terms once. -/

private def crossTerms : List (Nat × Nat) :=
  (List.range 4).flatMap fun i => (List.range' (i+1) (4-(i+1))).map fun j => (i,j)

private def diagonal : List (Nat × Nat) := (List.range 4).map fun i => (i,i)

private def crossColumns {w n : Usize} (a : Array (Array U64 w) n) (off : Nat) : Packed w :=
  (List.range 4).foldl (fun out i => row a a off i (i+1) out) (zeros w)

private def doubleStep {w : Usize} (out : Packed w) (i : Nat) : Packed w :=
  out.set (usize i) (addVec out[i]! out[i]!)

private def doubleColumns {w : Usize} (a : Packed w) : Packed w :=
  (List.range 8).foldl doubleStep a

private def squareColumns {w n : Usize} (a : Array (Array U64 w) n) (off : Nat) : Packed w :=
  diagonal.foldl (addPair a a off) (doubleColumns (crossColumns a off))

private theorem usize_twice (i : Nat) (hi : i < 4) :
    2#usize * usize i = ok (usize (i+i)) := by
  have hv := usize_val i (by omega)
  have h : (2#usize : Usize).val * (usize i).val ≤ UScalar.cMax .Usize := by
    rw [hv]
    exact small_fits _ (by change 2*i ≤ 16; omega)
  rw [Solidus416Core.FieldProofs.mul_index _ _ h]
  congr 1
  apply UScalar.eq_of_val_eq
  change 2*(usize i).val = (usize (i+i)).val
  rw [usize_val (i+i) (by omega), hv]
  omega

private theorem usize_lt8 (n : Nat) (h : n ≤ 16) : usize n < 8#usize ↔ n < 8 := by
  change (usize n).val < 8 ↔ _
  rw [usize_val _ h]

local macro "square_schedule" "[" ty:term "," width:term "," input:term "," off:term ","
    bound:term "," size:term "," prodRow:term "," run:ident "," scan0:ident "," body0:ident ","
    nested:ident "," scan1:ident "," body1:ident "," scan2:ident "," body2:ident ","
    zero:ident "," splat:ident "," add:ident "," lo:ident "," hiOp:ident "]" : tactic =>
  `(tactic| (
    have hoff : $off+4 ≤ ($ty : Usize).val := $bound
    have hsize : ($ty : Usize).val ≤ 8 := $size
    have e0 : $scan0 $input (usize $off) (zeros $width) (usize 0) =
        ok (crossColumns $input $off) := by
      unfold $scan0 crossColumns
      rw [← show List.range' 0 (4-0) = List.range 4 by decide]
      refine run_range (fun (out,i) => $body0 $input (usize $off) out i)
        (fun out i => (out,i)) id (fun out i => row $input $input $off i (i+1) out) 4
        ?_ ?_ (zeros $width) 0 (by decide)
      · intro out i hi
        have hl := (usize_lt4 i (by omega)).2 hi
        have hr : $nested $input (usize $off) out (usize i) (usize (i+1)) =
            ok (row $input $input $off i (i+1) out) := by
          exact ($prodRow) i (i+1) hi (by omega) out
        unfold $body0
        simp only [hl, ite_true, usize_next i (by omega), hr, bind_ok]
      · intro out
        have h : ¬ usize 4 < 4#usize := by rw [usize_lt4 4 (by decide)]; decide
        unfold $body0
        simp only [h, ite_false, id]
    have e1 (a : Packed $width) : $scan1 a (usize 0) = ok (doubleColumns a) := by
      unfold $scan1 doubleColumns
      rw [← show List.range' 0 (8-0) = List.range 8 by decide]
      refine run_range (fun (out,i) => $body1 out i) (fun out i => (out,i)) id
        doubleStep 8 ?_ ?_ a 0 (by decide)
      · intro out i hi
        have hl := (usize_lt8 i (by omega)).2 hi
        unfold $body1 $add doubleStep addVec
        simp only [hl, ite_true, usize_read out i (by omega) hi, usize_write out i _ (by omega) hi,
          usize_next i (by omega), bind_ok]
      · intro out
        have h : ¬ usize 8 < 8#usize := by rw [usize_lt8 8 (by decide)]; decide
        unfold $body1
        simp only [h, ite_false, id]
    have e2 (a : Packed $width) :
        $scan2 $input (usize $off) a (usize 0) = ok (diagonal.foldl (addPair $input $input $off) a) := by
      unfold $scan2 diagonal
      rw [List.foldl_map, ← show List.range' 0 (4-0) = List.range 4 by decide]
      refine run_range (fun (out,i) => $body2 $input (usize $off) out i) (fun out i => (out,i)) id
        (fun out i => addPair $input $input $off out (i,i)) 4 ?_ ?_ a 0 (by decide)
      · intro out i hi
        have hl := (usize_lt4 i (by omega)).2 hi
        have h₁ : $off+i < ($ty : Usize).val := by omega
        have h₂ : i+i < (8#usize : Usize).val := by change i+i < 8; omega
        have h₃ : i+i+1 < (8#usize : Usize).val := by change i+i+1 < 8; omega
        unfold $body2 $lo $hiOp addPair accumulate
        simp only [hl, ite_true, usize_add $off i (by omega), usize_twice i hi,
          usize_read $input ($off+i) (by omega) h₁, usize_read out (i+i) (by omega) h₂,
          usize_read _ (i+i+1) (by omega) h₃, usize_next (i+i) (by omega), usize_next i (by omega),
          usize_write _ (i+i) _ (by omega) h₂, usize_write _ (i+i+1) _ (by omega) h₃,
          read_after_neighbor _ _ (i+i) (by omega), bind_ok]
      · intro out
        have h : ¬ usize 4 < 4#usize := by rw [usize_lt4 4 (by decide)]; decide
        unfold $body2
        simp only [h, ite_false, id]
    unfold $run $zero $splat squareColumns
    unfold zeros at e0
    simp only [← usize_zero, e0, e1, e2, bind_ok]))

private theorem fe4_square_schedule {n : Usize} (a : Array simd.Vec4 n) (off : Nat)
    (ho : off + 4 ≤ n.val) (hn : n.val ≤ 8) :
    field.Fe4.sqr4 a (usize off) = ok (squareColumns a off) := by
  square_schedule [n, 4#usize, a, off, ho, hn, fe4_product_row a a off ho hn,
    field.Fe4.sqr4, field.Fe4.sqr4_loop0, field.Fe4.sqr4_loop0.body,
    field.Fe4.sqr4_loop0_loop0, field.Fe4.sqr4_loop1, field.Fe4.sqr4_loop1.body,
    field.Fe4.sqr4_loop2, field.Fe4.sqr4_loop2.body, simd.Vec4.ZERO, simd.Vec4.splat, simd.Vec4.add,
    simd.Vec4.madd52lo, simd.Vec4.madd52hi]

private theorem fe8_square_schedule {n : Usize} (a : Array simd.Vec8 n) (off : Nat)
    (ho : off + 4 ≤ n.val) (hn : n.val ≤ 8) :
    field.Fe8.sqr4 a (usize off) = ok (squareColumns a off) := by
  square_schedule [n, 8#usize, a, off, ho, hn, fe8_product_row a a off ho hn,
    field.Fe8.sqr4, field.Fe8.sqr4_loop0, field.Fe8.sqr4_loop0.body,
    field.Fe8.sqr4_loop0_loop0, field.Fe8.sqr4_loop1, field.Fe8.sqr4_loop1.body,
    field.Fe8.sqr4_loop2, field.Fe8.sqr4_loop2.body, simd.Vec8.ZERO, simd.Vec8.splat, simd.Vec8.add,
    simd.Vec8.madd52lo, simd.Vec8.madd52hi]

attribute [local irreducible] squareColumns crossColumns doubleColumns doubleStep

private theorem cross_fold {w n : Usize} (a : Array (Array U64 w) n) (off : Nat) :
    crossColumns a off = crossTerms.foldl (addPair a a off) (zeros w) := by
  simp only [crossColumns, crossTerms, List.foldl_flatMap, List.foldl_map, row, addPair]

private theorem cross_small (q : Nat × Nat) (h : q ∈ crossTerms) : q.1 < 4 ∧ q.2 < 4 := by
  simp only [crossTerms, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_range'] at h
  obtain ⟨i,hi,j,hj,he⟩ := h
  subst q
  exact ⟨hi,by omega⟩

private theorem diagonal_small (q : Nat × Nat) (h : q ∈ diagonal) : q.1 < 4 ∧ q.2 < 4 := by
  simp only [diagonal, List.mem_map, List.mem_range] at h
  obtain ⟨i,hi,he⟩ := h
  subst q
  exact ⟨hi,hi⟩

private theorem double_columns_digit {w : Usize} (a : Packed w)
    (c l : Nat) (hc : c < 8) (hl : l < w.val) :
    laneDigit (doubleColumns a) l c = (laneDigit a l c + laneDigit a l c) % 2^64 := by
  have run (li : List Nat) (hn : li.Nodup) (hi : ∀ i ∈ li, i < 8) (out : Packed w) :
      (li.foldl doubleStep out)[c]! = if c ∈ li then addVec out[c]! out[c]! else out[c]! := by
    induction li generalizing out with
    | nil => simp
    | cons i li ih =>
      obtain ⟨hn₁,hn₂⟩ := List.nodup_cons.mp hn
      have hs := hi i (by simp)
      rw [List.foldl_cons, ih hn₂ (fun j hj => hi j (List.mem_cons_of_mem _ hj))]
      unfold doubleStep
      rw [set_usize_read _ _ _ _ (by omega) (show c < (8#usize : Usize).val from hc)]
      by_cases eq : i = c
      · subst i
        simp only [hn₁, ite_false, eq_self, ite_true, List.mem_cons, true_or]
      · simp only [eq, Ne.symm eq, ite_false, List.mem_cons, false_or]
  unfold laneDigit
  have wordEq := run (List.range 8) List.nodup_range
    (fun i hi => List.mem_range.mp hi) a
  unfold doubleColumns
  rw [wordEq, ite_eq_left (List.mem_range.mpr hc)]
  rw [addVec, simd.zipLanes, lanes_read _ l hl, U64.wrapping_add_val_eq]
  simp only [UScalar.size_def, UScalarTy.U64_numBits_eq]

private theorem square_column_mass (a : Nat → Nat) (c : Nat) :
    (columnSum a a crossTerms c + columnSum a a crossTerms c) + columnSum a a diagonal c =
      columnSum a a pairs c := by
  have eq (i j k : Nat) :
      pairPart a a k (i,j) = pairPart a a k (j,i) := by
    unfold pairPart
    dsimp only
    rw [Nat.mul_comm (a i), Nat.add_comm i j]
  -- Expand the three finite schedules, then match the two orientations of
  -- each off-diagonal product. The column selector stays symbolic.
  simp only [columnSum, pairs, crossTerms, diagonal,
    show List.range 4 = [0,1,2,3] by decide, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    show List.range' 1 (4-(0+1)) = [1,2,3] by decide,
    show List.range' 2 (4-(1+1)) = [2,3] by decide,
    show List.range' 3 (4-(2+1)) = [3] by decide,
    show List.range' 4 (4-(3+1)) = [] by decide,
    List.sum_cons, List.sum_nil]
  rw [eq 1 0 c, eq 2 0 c, eq 2 1 c, eq 3 0 c, eq 3 1 c, eq 3 2 c]
  omega

private theorem square_columns_eq {w n : Usize} (a : Array (Array U64 w) n) (off : Nat)
    (ha : ∀ l < w.val, ∀ i < 4, (a[off+i]!)[l]!.val < B) :
    squareColumns a off = productColumns a a off := by
  apply Solidus416Core.FieldProofs.array_ext_of_reads (n := 8#usize)
  intro c hc
  apply Solidus416Core.FieldProofs.array_ext_of_reads (n := w)
  intro l hl
  apply UScalar.eq_of_val_eq
  change laneDigit (squareColumns a off) l c = laneDigit (productColumns a a off) l c
  unfold squareColumns
  rw [accumulate_fold a a off diagonal c l hc hl diagonal_small (ha l hl) (ha l hl),
    double_columns_digit _ c l hc hl, cross_fold,
    accumulate_fold a a off crossTerms c l hc hl cross_small (ha l hl) (ha l hl)]
  have h0 : laneDigit (zeros w) l c = 0 := by
    unfold laneDigit zeros
    rw [Solidus416Core.FieldProofs.read_repeat _ c hc, Solidus416Core.FieldProofs.read_repeat _ l hl]
    rfl
  have modEq (x y m : Nat) : (x % m + x % m + y) % m = (x+x+y) % m := by
    have h : (x % m + x % m) % m = (x+x) % m := by
      rw [Nat.mod_add_mod, Nat.add_mod_mod]
    calc
      _ = ((x % m + x % m) % m + y) % m := (Nat.mod_add_mod ..).symm
      _ = ((x+x) % m + y) % m := congrArg (fun t => (t+y) % m) h
      _ = _ := Nat.mod_add_mod ..
  rw [h0, Nat.zero_add, Nat.mod_add_mod, modEq, square_column_mass]
  have el := product_columns_lane a a off c l hc hl (ha l hl) (ha l hl)
  have hb : columnSum (fun i => (a[off+i]!)[l]!.val)
      (fun i => (a[off+i]!)[l]!.val) pairs c < 2^64 := by
    rw [← el.1]
    exact el.2.trans (by decide : 7*B < 2^64)
  rw [el.1, Nat.mod_eq_of_lt hb]


private theorem fe4_square_columns {n : Usize} (a : Array simd.Vec4 n) (off : Nat)
    (ho : off + 4 ≤ n.val) (hn : n.val ≤ 8)
    (ha : ∀ l < 4, ∀ i < 4, (a[off+i]!)[l]!.val < B) :
    field.Fe4.sqr4 a (usize off) = ok (productColumns a a off) :=
  (fe4_square_schedule a off ho hn).trans (congrArg ok (square_columns_eq a off ha))

private theorem fe8_square_columns {n : Usize} (a : Array simd.Vec8 n) (off : Nat)
    (ho : off + 4 ≤ n.val) (hn : n.val ≤ 8)
    (ha : ∀ l < 8, ∀ i < 4, (a[off+i]!)[l]!.val < B) :
    field.Fe8.sqr4 a (usize off) = ok (productColumns a a off) :=
  (fe8_square_schedule a off ho hn).trans (congrArg ok (square_columns_eq a off ha))

local macro "full_square_proof" "[" input:term "," valid:term "," run:ident ","
    halves:term "," product:term "," karatsuba:term "," reduce:term "]" : tactic =>
  `(tactic| (
    obtain ⟨bd, val⟩ := productInputs $input $input $valid $valid
    obtain ⟨r, ER, V, H⟩ := $reduce _ bd
    refine ⟨r, ?_, V, fun l hl => (H l hl).trans (val l hl)⟩
    have h₁ := $halves $input
    have h₂ := $product $input 0 (by decide) (by decide) (fun l hl i hi => by
      simpa only [Nat.zero_add, laneDigit] using ($valid) l hl i (by omega : i < 8))
    have h₃ := $product $input 4 (by decide) (by decide) (fun l hl i hi => by
      exact ($valid) l hl (4+i) (by omega : 4+i < 8))
    have h₄ := $product (halfSum $input).1 0 (by decide) (by decide) (fun l hl i hi => by
      simpa only [Nat.zero_add, halfDigit] using (halves_bound_mass $input $valid l hl).1 i hi)
    have e4 : usize 4 = 4#usize := by decide
    rw [usize_zero] at h₂ h₄
    rw [e4] at h₃
    unfold $run
    rw [h₁, bind_ok]
    have e := $karatsuba (productColumns $input $input 0) (productColumns $input $input 4)
      (productColumns (halfSum $input).1 (halfSum $input).1 0)
      (halfSum $input).1 (halfSum $input).1 (halfSum $input).2 (halfSum $input).2
    simp only [h₂,h₃,h₄,bind_ok]
    first | exact e.trans ER | (change Std.bind _ _ = _; rw [h₄, bind_ok]; exact e.trans ER)))

theorem fe4_square (a : field.Fe4) (ha : FieldProofs.Valid a) :
    ∃ r, field.Fe4.square a = ok r ∧ FieldProofs.Valid r ∧
      ∀ l < 4, FieldProofs.laneField r l = FieldProofs.laneField a l * FieldProofs.laneField a l := by
  full_square_proof [a, ha, field.Fe4.square, fe4_half_schedule, fe4_square_columns,
    fe4_karatsuba_schedule, FieldProofs.fe4_carry_reduce]

theorem fe8_square (a : field.Fe8) (ha : FieldProofs.Valid a) :
    ∃ r, field.Fe8.square a = ok r ∧ FieldProofs.Valid r ∧
      ∀ l < 8, FieldProofs.laneField r l = FieldProofs.laneField a l * FieldProofs.laneField a l := by
  full_square_proof [a, ha, field.Fe8.square, fe8_half_schedule, fe8_square_columns,
    fe8_karatsuba_schedule, FieldProofs.fe8_carry_reduce]

theorem fe4_square_power (a : field.Fe4) (ha : FieldProofs.Valid a) :
    ∃ r, field.Fe4.square a = ok r ∧ FieldProofs.Valid r ∧
      ∀ l < 4, FieldProofs.laneField r l = (FieldProofs.laneField a l)^2 := by
  obtain ⟨r,er,hr,h⟩ := fe4_square a ha
  exact ⟨r,er,hr,fun l hl => (h l hl).trans (Lean.Grind.Semiring.pow_two _).symm⟩

theorem fe8_square_power (a : field.Fe8) (ha : FieldProofs.Valid a) :
    ∃ r, field.Fe8.square a = ok r ∧ FieldProofs.Valid r ∧
      ∀ l < 8, FieldProofs.laneField r l = (FieldProofs.laneField a l)^2 := by
  obtain ⟨r,er,hr,h⟩ := fe8_square a ha
  exact ⟨r,er,hr,fun l hl => (h l hl).trans (Lean.Grind.Semiring.pow_two _).symm⟩

end Solidus416IfmaCore.FieldProductProofs

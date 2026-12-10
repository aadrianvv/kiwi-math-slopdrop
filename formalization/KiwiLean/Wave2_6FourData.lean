module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-! The 37 vertices and five midpoint witnesses for Wave 2.6 in dimension four.

The coordinates and exposing weights are the projection of the source construction
in the affine lattice where the five coordinates sum to one.
-/

public section
namespace KiwiLean.Wave2_6

open Finset

/-- Integer coordinates in the four-dimensional affine chart. -/
abbrev Point4 := Fin 4 → ℤ

/-- Integer linear objective in the affine chart. -/
@[expose] def dot4 (w x : Point4) : ℤ := ∑ j, w j * x j

@[expose] public section RawEncoding

/-- Computable four-coordinate encoding for the finite geometric checks. -/
structure RawPoint4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

end RawEncoding

@[expose] def RawPoint4.toPoint (x : RawPoint4) : Point4 := ![x.a, x.b, x.c, x.d]

private def ofPoint4 (x : Point4) : RawPoint4 := ⟨x 0, x 1, x 2, x 3⟩

private theorem ofPoint4_toPoint (x : RawPoint4) : ofPoint4 x.toPoint = x := by
  cases x
  rfl

theorem RawPoint4.toPoint_injective : Function.Injective RawPoint4.toPoint :=
  Function.LeftInverse.injective ofPoint4_toPoint

@[expose] def rawEmbedding4 : RawPoint4 ↪ Point4 :=
  ⟨RawPoint4.toPoint, RawPoint4.toPoint_injective⟩

@[expose] def rawDot4 (w x : RawPoint4) : ℤ :=
  w.a*x.a + w.b*x.b + w.c*x.c + w.d*x.d

theorem rawDot4_eq (w x : RawPoint4) : rawDot4 w x = dot4 w.toPoint x.toPoint := by
  simp [dot4, rawDot4, RawPoint4.toPoint, Fin.sum_univ_succ, add_assoc]

@[expose] def exposureTable4 : List (RawPoint4 × RawPoint4) :=
  [
    (⟨-1, -1, 1, 1⟩, ⟨-1, -1, 0, 0⟩),
    (⟨-1, 0, 0, 1⟩, ⟨-10100, -100, -110, 0⟩),
    (⟨-1, 0, 1, 0⟩, ⟨-10100, -100, 0, -110⟩),
    (⟨-1, 0, 1, 1⟩, ⟨-9990, 10, 110, 110⟩),
    (⟨-1, 1, 0, 0⟩, ⟨-10100, -1, -100, -100⟩),
    (⟨-1, 1, 0, 1⟩, ⟨-10000, 99, 0, 100⟩),
    (⟨-1, 1, 1, 0⟩, ⟨-10000, 99, 100, 0⟩),
    (⟨-1, 2, 0, 0⟩, ⟨0, 1, 0, 0⟩),
    (⟨0, -1, 0, 1⟩, ⟨-100, -10100, -110, 0⟩),
    (⟨0, -1, 1, 0⟩, ⟨-100, -10100, -1, -110⟩),
    (⟨0, -1, 1, 1⟩, ⟨10, -9990, 109, 110⟩),
    (⟨0, -1, 2, 0⟩, ⟨0, 0, 1, 0⟩),
    (⟨0, 0, -1, 1⟩, ⟨-100, -100, -10100, -1⟩),
    (⟨0, 0, -1, 2⟩, ⟨0, 0, 0, 1⟩),
    (⟨0, 0, 0, -1⟩, ⟨-1, -1, -1, -1⟩),
    (⟨0, 0, 1, -1⟩, ⟨-99, -99, 1, -10099⟩),
    (⟨0, 0, 1, 1⟩, ⟨10000, 10000, 10100, 10100⟩),
    (⟨0, 1, -1, 0⟩, ⟨-110, 0, -10100, -100⟩),
    (⟨0, 1, -1, 1⟩, ⟨0, 100, -10000, 99⟩),
    (⟨0, 1, 0, -1⟩, ⟨-109, 1, -99, -10099⟩),
    (⟨0, 1, 0, 1⟩, ⟨10000, 10100, 10000, 10100⟩),
    (⟨0, 1, 1, -1⟩, ⟨0, 100, 100, -10000⟩),
    (⟨0, 1, 1, 0⟩, ⟨10000, 10100, 10100, 10000⟩),
    (⟨1, -1, 0, 0⟩, ⟨0, -10100, -100, -100⟩),
    (⟨1, -1, 0, 1⟩, ⟨100, -10000, 0, 100⟩),
    (⟨1, -1, 1, 0⟩, ⟨100, -10000, 99, 0⟩),
    (⟨1, 0, -1, 0⟩, ⟨0, -110, -10100, -100⟩),
    (⟨1, 0, -1, 1⟩, ⟨100, 0, -10000, 99⟩),
    (⟨1, 0, 0, -1⟩, ⟨1, -109, -99, -10099⟩),
    (⟨1, 0, 0, 1⟩, ⟨10099, 10000, 10000, 10100⟩),
    (⟨1, 0, 1, -1⟩, ⟨100, 0, 100, -10000⟩),
    (⟨1, 0, 1, 0⟩, ⟨10099, 10000, 10100, 10000⟩),
    (⟨1, 1, -1, -1⟩, ⟨0, 0, -1, -1⟩),
    (⟨1, 1, -1, 0⟩, ⟨110, 110, -9990, 10⟩),
    (⟨1, 1, 0, -1⟩, ⟨110, 110, 10, -9990⟩),
    (⟨1, 1, 0, 0⟩, ⟨10099, 10100, 10000, 10000⟩),
    (⟨2, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩)
  ]

@[expose] def midpointTable4 : List (RawPoint4 × RawPoint4 × RawPoint4) :=
  [
    (⟨1, 0, 0, 0⟩, ⟨1, 1, -1, 0⟩, ⟨1, -1, 1, 0⟩),
    (⟨0, 1, 0, 0⟩, ⟨1, 1, -1, 0⟩, ⟨-1, 1, 1, 0⟩),
    (⟨0, 0, 1, 0⟩, ⟨1, -1, 1, 0⟩, ⟨-1, 1, 1, 0⟩),
    (⟨0, 0, 0, 1⟩, ⟨1, -1, 0, 1⟩, ⟨-1, 1, 0, 1⟩),
    (⟨0, 0, 0, 0⟩, ⟨1, -1, 0, 0⟩, ⟨-1, 1, 0, 0⟩)
  ]

@[expose] def rawV4 : Finset RawPoint4 := (exposureTable4.map Prod.fst).toFinset

@[expose] def rawE4 : Finset RawPoint4 := (midpointTable4.map Prod.fst).toFinset

/-- The 37 projected vertices. -/
@[expose] def V4 : Finset Point4 := rawV4.map rawEmbedding4

/-- The projected standard coordinate vectors, the five nonvertices. -/
@[expose] def E4 : Finset Point4 := rawE4.map rawEmbedding4

theorem card_V4 : V4.card = 37 := by
  rw [V4, Finset.card_map]
  decide +kernel

theorem card_E4 : E4.card = 5 := by
  rw [E4, Finset.card_map]
  decide +kernel

private theorem rawV4_disjoint_rawE4 : Disjoint rawV4 rawE4 := by decide +kernel

theorem disjoint_V4_E4 : Disjoint V4 E4 := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, he⟩ := Finset.mem_map.mp hy
  obtain rfl : b = a := rawEmbedding4.injective he
  exact Finset.disjoint_left.mp rawV4_disjoint_rawE4 ha hb

private theorem rawV4_in_box :
    ∀ x ∈ rawV4, ∀ j : Fin 4, -1 ≤ x.toPoint j ∧ x.toPoint j ≤ 2 := by decide +kernel

theorem V4_in_box : ∀ v ∈ V4, ∀ j, -1 ≤ v j ∧ v j ≤ 2 := by
  intro v hv j
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
  exact rawV4_in_box x hx j

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem exposures_checked :
    ∀ vw ∈ exposureTable4, ∀ x ∈ rawV4, x ≠ vw.1 →
      rawDot4 vw.2 x < rawDot4 vw.2 vw.1 := by decide +kernel

/-- Every listed generator has a strict integer exposing objective. -/
theorem V4_exposes :
    ∀ v ∈ V4, ∃ w : Point4, ∀ u ∈ V4, u ≠ v → dot4 w u < dot4 w v := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨vw, htable, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  refine ⟨vw.2.toPoint, fun u hu hne => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hu
  have hraw : y ≠ vw.1 := fun h => hne (congrArg rawEmbedding4 h)
  change dot4 vw.2.toPoint y.toPoint < dot4 vw.2.toPoint vw.1.toPoint
  rw [← rawDot4_eq, ← rawDot4_eq]
  exact exposures_checked vw htable y hy hraw

private theorem midpoints_checked :
    ∀ t ∈ midpointTable4, t.2.1 ∈ rawV4 ∧ t.2.2 ∈ rawV4 ∧ t.2.1 ≠ t.2.2 ∧
      ∀ j : Fin 4, t.2.1.toPoint j + t.2.2.toPoint j = 2 * t.1.toPoint j := by decide +kernel

/-- Each listed nonvertex is a midpoint of two distinct generators. -/
theorem E4_midpoints : ∀ e ∈ E4, ∃ u ∈ V4, ∃ v ∈ V4,
    u ≠ v ∧ ∀ j, u j + v j = 2 * e j := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  obtain ⟨hu, hv, hne, hmid⟩ := midpoints_checked t ht
  exact ⟨t.2.1.toPoint, Finset.mem_map.mpr ⟨_, hu, rfl⟩, t.2.2.toPoint,
    Finset.mem_map.mpr ⟨_, hv, rfl⟩, fun h => hne (rawEmbedding4.injective h), hmid⟩

private abbrev BoxCode4 := Fin 4 × Fin 4 × Fin 4 × Fin 4

private def decodeBox4 (t : BoxCode4) : RawPoint4 :=
  ⟨(t.1.val : ℤ)-1, (t.2.1.val : ℤ)-1, (t.2.2.1.val : ℤ)-1, (t.2.2.2.val : ℤ)-1⟩

private def appendFifth (z : RawPoint4) : Fin 5 → ℤ :=
  ![z.a, z.b, z.c, z.d, 1-z.a-z.b-z.c-z.d]

private def projectObjective (w : Fin 5 → ℤ) : RawPoint4 :=
  ⟨w 0 - w 4, w 1 - w 4, w 2 - w 4, w 3 - w 4⟩

/-- Outside the five-dimensional box, use the fifth coordinate. A point
with a two is compared first to the unique generator maximizing that
coordinate. Otherwise only the two-negative-coordinate pattern can be absent. -/
private def candidateSeparator4 (z : RawPoint4) : RawPoint4 :=
  let a := appendFifth z
  if a 4 < -1 then ⟨1,1,1,1⟩
  else if 2 < a 4 then ⟨-1,-1,-1,-1⟩
  else match (List.finRange 5).find? (fun i => a i == 2) with
    | some j =>
      let y (i : Fin 5) : ℤ := (if i = j then 2 else 0) - (if i = j-1 then 1 else 0)
      match (List.finRange 5).find? (fun i => a i != y i) with
      | some k => projectObjective (fun i => (if i = j then 10 else 0) +
          if i = k then (if y k < a k then 1 else -1) else 0)
      | none => ⟨0,0,0,0⟩
    | none => projectObjective (fun i => if a i = -1 then -1 else 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem box_separators_checked : ∀ t : BoxCode4,
    decodeBox4 t ∉ rawV4 ∪ rawE4 →
    ∀ v ∈ rawV4, rawDot4 (candidateSeparator4 (decodeBox4 t)) v <
      rawDot4 (candidateSeparator4 (decodeBox4 t)) (decodeBox4 t) := by
  decide +kernel

/-- Every integer point in the box outside the two listed sets is strictly
separated from every generator by an integer linear objective. -/
theorem box4_separation (z : Point4) (hz : ∀ j, -1 ≤ z j ∧ z j ≤ 2)
    (hout : z ∉ V4 ∪ E4) : ∃ w : Point4, ∀ v ∈ V4, dot4 w v < dot4 w z := by
  let c (j : Fin 4) : Fin 4 := ⟨(z j + 1).toNat, by have := hz j; omega⟩
  let t : BoxCode4 := (c 0, c 1, c 2, c 3)
  have hc (j : Fin 4) : ((c j).val : ℤ) - 1 = z j := by
    dsimp [c]
    have := hz j
    omega
  have he : (decodeBox4 t).toPoint = z := by
    funext j
    fin_cases j
    · exact hc 0
    · exact hc 1
    · exact hc 2
    · exact hc 3
  have hout' : decodeBox4 t ∉ rawV4 ∪ rawE4 := by
    intro h
    apply hout
    rw [← he]
    rcases Finset.mem_union.mp h with hV | hE
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, hV, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_, hE, rfl⟩)
  let w := candidateSeparator4 (decodeBox4 t)
  refine ⟨w.toPoint, fun v hv => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
  rw [← he]
  change dot4 w.toPoint x.toPoint < dot4 w.toPoint (decodeBox4 t).toPoint
  rw [← rawDot4_eq, ← rawDot4_eq]
  exact box_separators_checked t hout' x hx

#print axioms card_V4
#print axioms card_E4
#print axioms disjoint_V4_E4
#print axioms V4_in_box
#print axioms V4_exposes
#print axioms E4_midpoints
#print axioms box4_separation

end KiwiLean.Wave2_6

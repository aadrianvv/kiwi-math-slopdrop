import KiwiLean.S0047.EnlargedTwelveResidualTwisted
import KiwiLean.S0047.EnlargedHighTarget

/-! The other nine exceptional diagrams admit direct allocations at
staircase index eight. No loans are used. When the radius is odd the
first raw column is set aside before filling the short loads. -/
namespace KiwiLean.S0047.TwelveResidual
open ShortTail Greedy OAI.Saxl

def directData (r : ℕ) (μ : YoungDiagram) : Prop :=
  ∃ (a b B : ℕ) (raw ys : List ℕ),
    let xs := skipColumn raw (paritySkip r)
    3 ≤ a ∧ 2 ≤ b ∧ μ.transpose.rowLens = a::b::raw ∧
    B+5+deleted r raw = (staircase 8).card+r%2 ∧ r%2 ≤ deleted r raw ∧
    Fits ys (xs.map (min 4)) ∧ ys.sum = r ∧ (∀ i ∈ ys, i ≤ 4) ∧
    (r%2=1 ∨ ∀ i, 0 < i → ys.count i%2=0) ∧
    allCuts (Demand.palette 12 8 r) [a-3,b-2] xs ys (remain xs ys) B

private def loads (r : ℕ) : List ℕ :=
  if r = 16 then [0,0,0,0,0,4,4,4,4]
  else if r = 17 then [0,0,0,2,3,4,4,4]
  else if r = 18 then [0,0,0,2,2,3,3,4,4]
  else [0,0,0,2,2,4,4,4,4]

private def directCheck (r a b : ℕ) (raw : List ℕ) : Prop :=
  let ys := loads r
  let xs := skipColumn raw (paritySkip r)
  let z := deleted r raw
  let B := 31+r%2-z
  3 ≤ a ∧ 2 ≤ b ∧ B+5+z = 36+r%2 ∧ r%2 ≤ z ∧
    loadCheck ys (xs.map (min 4)) = true ∧ ys.sum = r ∧ (∀ i ∈ ys, i ≤ 4) ∧
    (r%2=1 ∨ ∀ i ∈ ys, 0 < i → ys.count i%2=0) ∧
    checkCuts (Demand.palette 12 8 r) [a-3,b-2] xs ys (remain xs ys) B = true

private instance (r a b : ℕ) (raw : List ℕ) : Decidable (directCheck r a b raw) := by
  unfold directCheck
  infer_instance

set_option maxHeartbeats 1000000 in
private theorem direct_table : ∀ h ∈ residualHeaders, h.1 ≠ 19 →
    let (r,a,b,c,q) := h
    directCheck r a b [c,q,10,10,10,10,10,10,10] := by
  decide +kernel

theorem direct_rigid (μ : YoungDiagram) {r : ℕ} (nr : r ≠ 19) (H : rigidShape r μ) :
    directData r μ := by
  obtain ⟨a,b,c,q,mem,cols⟩ := H
  let raw := [c,q,10,10,10,10,10,10,10]
  have K : directCheck r a b raw := direct_table _ mem nr
  obtain ⟨A,B,F,G,U,S,M,P,T⟩ := K
  refine ⟨a,b,31+r%2-deleted r raw,raw,loads r,A,B,cols,?_,G,load_sound U,S,M,?_,cuts_sound T⟩
  · rw [staircase_card]
    exact F
  · refine P.imp_right fun p i hi => ?_
    by_cases h : i ∈ loads r
    · exact p i h hi
    · rw [List.count_eq_zero.mpr h]

theorem residual_routes (μ : YoungDiagram) (r : ℕ) (upper : r ≤ 20)
    (area : μ.card = 78 + 2*r) (cut : μ.rowLen 0 + μ.rowLen 1 ≤ 22)
    (head : μ.colLen 0 + μ.colLen 1 + μ.colLen 2 + μ.colLen 3 ≤ 2*r+19)
    (lo : 9 ≤ μ.colLen 3) (hi : μ.colLen 3 ≤ 12) :
    (∃ x y z u v l lower, certified μ r (fiveSlots x y z u v) l lower) ∨
    directData r μ ∨ (r = 19 ∧ twistedData μ) := by
  obtain T | H := tiles_or_rigid μ r upper area cut head lo hi
  · exact Or.inl T
  right
  by_cases e : r = 19
  · subst r
    exact Or.inr ⟨rfl,twisted_rigid μ H⟩
  · exact Or.inl (direct_rigid μ e H)

#print axioms direct_rigid
#print axioms residual_routes
end KiwiLean.S0047.TwelveResidual

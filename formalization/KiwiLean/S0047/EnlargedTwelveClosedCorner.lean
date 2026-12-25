import KiwiLean.S0047.EnlargedTwelveResidualPacking
import KiwiLean.S0047.EnlargedAdaptiveChoice

/-! No exceptional pair table is needed in the small corner at index
twelve. The area forces fourth-column height at least nine. At heights
thirteen and fourteen, four active columns already suffice. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl Marked YoungDiagram

theorem corner_bound {μ : YoungDiagram} {k A : ℕ} (hk : 0 < k)
    (cut : rowPrefix μ k ≤ A) (j : ℕ) :
    μ.card + μ.colLen j*j ≤ rowPrefix μ.transpose j + A + (μ.colLen j-k)*(A/k) := by
  have B : μ.rowLen k ≤ A/k := (Nat.le_div_iff_mul_le hk).mpr (by
    simpa only [Nat.mul_comm (μ.rowLen k) k] using (last_row_bound μ k).trans cut)
  have bound (h : ℕ) : rowPrefix μ h ≤ A+(h-k)*(A/k) := by
    by_cases H : h ≤ k
    · exact ((rowPrefix_mono μ H).trans cut).trans (Nat.le_add_right ..)
    have le : k ≤ h := by omega
    clear H
    induction h,le using Nat.le_induction with
    | base => simpa using cut
    | succ i ki ih =>
      have step := (μ.rowLen_anti k i ki).trans B
      rw [rowPrefix_succ, show i+1-k=i-k+1 by omega, Nat.add_one_mul]
      omega
  rw [← corner_equality]
  exact (Nat.add_le_add_left (bound _) _).trans_eq (Nat.add_assoc ..).symm

theorem corner_bounds {μ : YoungDiagram} {r : ℕ} (upper : r ≤ 20)
    (area : μ.card = 78+2*r) (cut : rowPrefix μ 2 ≤ 22)
    (head : rowPrefix μ.transpose 4 ≤ 2*r+19) :
    9 ≤ μ.colLen 3 ∧ μ.colLen 3 ≤ 14 ∧
    6 ≤ μ.colLen 4 ∧ 6 ≤ μ.colLen 5 ∧ 6 ≤ μ.colLen 6 ∧
    3 ≤ μ.colLen 7 ∧ 1 ≤ μ.colLen 8 := by
  have A := corner_bound (by decide : 0 < 2) cut 3
  have B := corner_bound (by decide : 0 < 2) cut 6
  have C := corner_bound (by decide : 0 < 2) cut 7
  have E := corner_equality μ 8
  have h1 := μ.colLen_anti 0 1 (by decide)
  have h2 := μ.colLen_anti 1 2 (by decide)
  have h3 := μ.colLen_anti 2 3 (by decide)
  have h4 := μ.colLen_anti 3 4 (by decide)
  have h5 := μ.colLen_anti 4 5 (by decide)
  have h6 := μ.colLen_anti 5 6 (by decide)
  have h7 := μ.colLen_anti 6 7 (by decide)
  have h8 := μ.colLen_anti 7 8 (by decide)
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,rowLen_transpose]
    at A B C E head
  have pos : 0 < μ.colLen 8 := by
    by_contra! h
    rw [show μ.colLen 8 = 0 by omega,Finset.sum_range_zero] at E
    omega
  omega

private def tallLower : List ℕ := [13,13,13,13,6,6,6,3,1]
private def tallTail : List ℕ := [13,13,13,13,6,3,1]

private theorem tall_certificate (μ : YoungDiagram) (r : ℕ) (lo : 17 ≤ r) (hi : r ≤ 20)
    (fit : ∀ j (h : j < tallLower.length), tallLower[j] ≤ μ.colLen j) :
    certified μ r (fiveSlots 5 5 5 (r-15) 0) tallTail tallLower := by
  refine ⟨rfl,?_,?_,?_,?_,by decide +kernel,fit,?_⟩ <;>
    interval_cases r <;> decide +kernel

/-- All shapes with both small prefixes, including the complete former
critical list and every possible tail, have a concrete certificate. -/
theorem corner_routes {μ : YoungDiagram} {r : ℕ} (upper : r ≤ 20)
    (area : μ.card = 78+2*r) (cut : rowPrefix μ 2 ≤ 22)
    (head : rowPrefix μ.transpose 4 ≤ 2*r+19) :
    (∃ ps l lo, certified μ r ps l lo ∧ Clearance ps) ∨
      directData r μ ∨ (r = 19 ∧ twistedData μ) := by
  obtain ⟨low,_,h4,h5,h6,h7,h8⟩ := corner_bounds upper area cut head
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,rowLen_transpose]
    at cut head
  by_cases small : μ.colLen 3 ≤ 12
  · obtain ⟨x,y,z,u,v,l,lower,C⟩ | rest := residual_routes μ r upper area cut head low small
    · exact Or.inl ⟨_,_,_,C,slots_clear x y z u v⟩
    · exact Or.inr rest
  have h1 := μ.colLen_anti 0 1 (by decide)
  have h2 := μ.colLen_anti 1 2 (by decide)
  have h3 := μ.colLen_anti 2 3 (by decide)
  left
  refine ⟨_,_,_,tall_certificate μ r (by omega) upper ?_,slots_clear 5 5 5 (r-15) 0⟩
  intro j hj
  change j < 9 at hj
  interval_cases j <;> simp only [tallLower,List.getElem_cons_zero,List.getElem_cons_succ] <;> omega

theorem corner_integral {μ : YoungDiagram} {r : ℕ} (upper : r ≤ 20)
    (area : μ.card = 78+2*r) (cut : rowPrefix μ 2 ≤ 22)
    (head : rowPrefix μ.transpose 4 ≤ 2*r+19) :
    (∃ ps l lo, certified μ r ps l lo ∧ Clearance ps) ∨
      packedDirect μ r ∨ (r = 19 ∧ packedTwisted μ) := by
  obtain T | D | ⟨rad,W⟩ := corner_routes upper area cut head
  · exact Or.inl T
  · exact Or.inr (Or.inl (pack_direct D))
  · exact Or.inr (Or.inr ⟨rad,pack_twisted (by omega) W⟩)

#print axioms corner_routes
#print axioms corner_integral
end
end KiwiLean.S0047.TwelveResidual

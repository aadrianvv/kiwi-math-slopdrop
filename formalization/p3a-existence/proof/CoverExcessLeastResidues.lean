import CoverExcessResidueShifts
import Mathlib.Data.Nat.ModEq

namespace KiwiLean.P3a
open Finset
open scoped BigOperators Classical

/-- A known cover gives a finite search bound for every residue class. -/
theorem exists_coverExcess_residue_le {B : Finset ℕ} (hz : 0 ∈ B) {E r : ℕ}
    (hE : IsCoverExcess B E) (hr : r < B.card) :
    ∃ k, IsCoverExcess B k ∧ k % B.card = r ∧ k ≤ E+(B.card-1)*(2*B.card) := by
  let d := B.card
  have hd : 0 < d := Finset.Nonempty.card_pos ⟨0,hz⟩
  let x := E % d + d - r
  let k := E + (d-1)*x
  have Hx : x+r=E%d+d := by
    exact Nat.sub_add_cancel (by omega)
  have h₁ : k+x = E+d*x := by
    have H : d = d-1+1 := (Nat.sub_add_cancel hd).symm
    change E+(d-1)*x+x = _
    conv_rhs => arg 2; arg 1; rw [H]
    ring
  have h₂ : (k+x) ≡ E [MOD d] := by
    rw [h₁]
    exact (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl E)).symm
  have h₃ : (r+x) ≡ E [MOD d] := by
    rw [Nat.add_comm r, Hx]
    have H : (E%d+d*1) ≡ E [MOD d] :=
      (Nat.modEq_add_modulus_mul_iff.mpr (Nat.mod_modEq E d).symm).symm
    simpa only [mul_one] using H
  have he : k ≡ r [MOD d] := Nat.ModEq.add_right_cancel' x (h₂.trans h₃.symm)
  refine ⟨k,isCoverExcess_add_residue_shift B hz hE x,(show k % d = r % d from he).trans (Nat.mod_eq_of_lt hr),?_⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by have := Nat.mod_lt E hd; dsimp [x]; omega)) _

/-- All candidates for an admissible residue can be tested using the
executable finite-state cover machine. -/
def coverResidueCandidates (B : Finset ℕ) (E r : ℕ) : Finset ℕ :=
  (Finset.range (E+(B.card-1)*(2*B.card)+1)).filter
    (fun k => k % B.card = r ∧ coverCostTest B k = true)

theorem coverResidueCandidates_nonempty {B : Finset ℕ} (hz : 0 ∈ B) {E r : ℕ}
    (hE : IsCoverExcess B E) (hr : r < B.card) : (coverResidueCandidates B E r).Nonempty := by
  obtain ⟨k,hk,hkr,hbd⟩ := exists_coverExcess_residue_le hz hE hr
  exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hkr,(coverCostTest_iff _ _).mpr hk⟩⟩

def leastCoverResidue (B : Finset ℕ) (E r : ℕ) (h : (coverResidueCandidates B E r).Nonempty) : ℕ :=
  (coverResidueCandidates B E r).min' h

/-- A bounded minimum plus the padding step describes exactly the complete
arithmetic progression of excess values in that residue. -/
theorem coverExcess_iff_leastResidue {B : Finset ℕ} (hz : 0 ∈ B) {k : ℕ}
    (hk : k ∈ B) (hk0 : k ≠ 0) {E r : ℕ}
    (h : (coverResidueCandidates B E r).Nonempty) (x : ℕ) (hr : x % B.card = r) :
    IsCoverExcess B x ↔ leastCoverResidue B E r h ≤ x := by
  let L := leastCoverResidue B E r h
  have hL : L ∈ coverResidueCandidates B E r := Finset.min'_mem _ _
  have ⟨hbL,hmL,hcL⟩ := Finset.mem_filter.mp hL
  constructor
  · intro hx
    by_cases hbd : x < E+(B.card-1)*(2*B.card)+1
    · exact Finset.min'_le _ _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hbd,hr,(coverCostTest_iff _ _).mpr hx⟩)
    · have hL' := Finset.mem_range.mp hbL
      omega
  · intro hx
    have hx' : L ≤ x := hx
    have hmod : L ≡ x [MOD B.card] := hmL.trans hr.symm
    obtain ⟨m,he⟩ := (Nat.modEq_iff_dvd' hx').mp hmod
    have hxx : x = L + B.card*m := by omega
    rw [hxx]
    exact isCoverExcess_add_multiple B hz hk hk0 ((coverCostTest_iff _ _).mp hcL) m

#print axioms coverExcess_iff_leastResidue
end KiwiLean.P3a

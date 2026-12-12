import KiwiLean.P3aOnsetFinite
import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic

namespace KiwiLean.FlagshipP3aOnset

/-- Direct triangular reconstruction of the indicator of a cover by 0,1,5. -/
def forcedCoverCoeff (L : List ℕ) (n : ℕ) : ℤ :=
  1 + (L.count n : ℤ) - (if _h : 1≤n then forcedCoverCoeff L (n-1) else 0) -
    (if _h : 5≤n then forcedCoverCoeff L (n-5) else 0)
termination_by n
decreasing_by all_goals omega

theorem forcedCoverCoeff_correct {L : List ℕ} {T : ℕ→ℤ} (h : compatible L T) (n : ℕ) :
    forcedCoverCoeff L n = T n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [forcedCoverCoeff]
    have H := h n
    by_cases h1 : 1≤n <;> by_cases h5 : 5≤n
    · rw [dite_eq_left h1,dite_eq_left h5,ih _ (by omega),ih _ (by omega)]
      simp only [ite_eq_left h1,ite_eq_left h5] at H
      omega
    · rw [dite_eq_left h1,dite_eq_right h5,ih _ (by omega)]
      simp only [ite_eq_left h1,ite_eq_right h5] at H
      omega
    · omega
    · rw [dite_eq_right h1,dite_eq_right h5]
      simp only [ite_eq_right h1,ite_eq_right h5] at H
      omega

def prefixBoolean (h : ℕ) (L : List ℕ) : Prop :=
  ∀ j : Fin h, forcedCoverCoeff L j.val=0 ∨ forcedCoverCoeff L j.val=1

instance (h : ℕ) (L : List ℕ) : Decidable (prefixBoolean h L) :=
  inferInstanceAs (Decidable (∀ j : Fin h, forcedCoverCoeff L j.val=0 ∨ forcedCoverCoeff L j.val=1))

theorem prefixBoolean_of_cover (h : ℕ) {L : List ℕ} (H : BooleanCover L) : prefixBoolean h L := by
  obtain ⟨T,hT,hc⟩ := H
  intro j
  rw [forcedCoverCoeff_correct hc]
  exact hT _

theorem finite_two_direct : ∀ a b : Fin 9, a≤b →
    cost [a.val,b.val] ≤ 66 → prefixBoolean 12 [a.val,b.val] →
    [a.val,b.val] = [1,6] := by decide +kernel

theorem finite_three_direct : ∀ a b c : Fin 9, a≤b → b≤c →
    cost [a.val,b.val,c.val] ≤ 296 → prefixBoolean 16 [a.val,b.val,c.val] →
    [a.val,b.val,c.val] = [3,5,8] := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem finite_four_direct : ∀ a b c d : Fin 9, a≤b → b≤c → c≤d →
    cost [a.val,b.val,c.val,d.val] ≤ 166 → prefixBoolean 20 [a.val,b.val,c.val,d.val] →
    [a.val,b.val,c.val,d.val] = [1,2,5,7] := by decide +kernel

theorem no_cover_zero : ¬BooleanCover [] := by
  intro h
  exact (by decide +kernel : ¬prefixBoolean 9 []) (prefixBoolean_of_cover 9 h)

private theorem reject_one_small : ∀ a : Fin 9, ¬prefixBoolean 9 [a.val] := by decide +kernel

theorem forcedCoverCoeff_congr_counts {L M : List ℕ} (n : ℕ)
    (h : ∀ j ≤ n, L.count j = M.count j) : forcedCoverCoeff L n = forcedCoverCoeff M n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    conv_lhs => rw [forcedCoverCoeff]
    conv_rhs => rw [forcedCoverCoeff]
    rw [h n le_rfl]
    by_cases h1 : 1≤n <;> by_cases h5 : 5≤n
    · rw [dite_eq_left h1,dite_eq_left h1,dite_eq_left h5,dite_eq_left h5,
        ih (n-1) (by omega) (fun j hj => h j (by omega)),
        ih (n-5) (by omega) (fun j hj => h j (by omega))]
    · rw [dite_eq_left h1,dite_eq_left h1,dite_eq_right h5,dite_eq_right h5,
        ih (n-1) (by omega) (fun j hj => h j (by omega))]
    · omega
    · rw [dite_eq_right h1,dite_eq_right h1,dite_eq_right h5,dite_eq_right h5]

theorem no_cover_one (j : ℕ) : ¬BooleanCover [j] := by
  intro h
  have H := prefixBoolean_of_cover 9 h
  by_cases hj : j<9
  · exact reject_one_small ⟨j,hj⟩ H
  · apply (by decide +kernel : ¬prefixBoolean 9 [])
    intro i
    have H' := H i
    have he : forcedCoverCoeff [j] i.val = forcedCoverCoeff [] i.val := by
      apply forcedCoverCoeff_congr_counts
      intro t ht
      have hh : j ≠ t := by have := i.isLt; omega
      simp [hh]
    rwa [he] at H'

#print axioms finite_two_direct
#print axioms finite_three_direct
#print axioms finite_four_direct
#print axioms no_cover_zero
#print axioms no_cover_one
end KiwiLean.FlagshipP3aOnset

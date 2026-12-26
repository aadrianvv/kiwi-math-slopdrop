import KiwiLean.S0047.FiniteThirdExpansion

/-! Three distinct corners give three paths of type (2,1) and a
single horizontal path. Each such asymmetric deletion contributes
at least three to either signed test. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

variable {n : ℕ} (p : Nat.Partition (n+3)) (s : Bool)

def ThirdGood (b : Nat.Partition n) : Prop :=
  GoodPair (partitionDiagram p) b ∧ 3 ≤ (thirdPaths p b).card

private lemma quadratic_nonneg (m : ℤ) (z : ℂ) (h : |z.re| ≤ 1) :
    0 ≤ ((m:ℂ) * ((m:ℂ) + z)).re := by
  simp
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rcases lt_trichotomy m 0 with l|e|g
  · have L : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · simp [e]
  have G : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  exact mul_nonneg (by linarith) (by linarith)

lemma std_nonneg (b : Nat.Partition n) : 0 ≤ (stdTerm p s b).re := by
  let m := ((thirdPaths p b).card:ℤ) -
    if (partitionDiagram p).InterlacedBy (partitionDiagram b) then 1 else 0
  have E : thirdMult p b = (m:ℂ) := by
    simp [m,thirdMult,apply_ite Int.cast]
  rw [stdTerm,E]
  apply quadratic_nonneg
  apply (Complex.abs_re_le_norm _).trans
  cases s <;> simpa [flipSign] using indicator_norm_le (partitionTableau b) true

lemma std_good {b : Nat.Partition n} (h : ThirdGood p b) :
    4 ≤ (stdTerm p s b).re := by
  obtain ⟨⟨le,_,asym⟩,count⟩ := h
  rw [stdTerm,thirdMult,ite_eq_left le,indicator_vanish _ asym,mul_zero,add_zero]
  have H : 3 ≤ ((thirdPaths p b).card:ℝ) := by exact_mod_cast count
  simp
  nlinarith

theorem third_floor (ha : (partitionDiagram p).transpose = partitionDiagram p)
    (S : Finset (Nat.Partition n)) (good : ∀ b ∈ S, ThirdGood p b) :
    3 * (S.card:ℝ) ≤
      (weightedBlock (show 3 ≤ n+3 by omega) (splitClass (partitionTableau p) s).val).re := by
  rw [third_formula p ha,Complex.re_sum]
  let f (b : Nat.Partition n) := (pairTerm (partitionDiagram p) false s b + stdTerm p s b / 2).re
  calc
    _ = ∑ _b ∈ S, (3:ℝ) := by simp [mul_comm]
    _ ≤ ∑ b ∈ S, f b := by
      apply sum_le_sum
      intro b hb
      unfold f
      rw [pair_good false s (good b hb).1]
      simp
      linarith [std_good p s (good b hb)]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ S)
      intro b _ _
      unfold f
      simp
      linarith [pair_nonneg (partitionDiagram p) false s b,std_nonneg p s b]

#print axioms third_floor
end
end KiwiLean.S0047.CriticalHook

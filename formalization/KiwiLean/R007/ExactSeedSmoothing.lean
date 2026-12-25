import KiwiLean.R007.ExactFirstSeedPrice

/-! Conditional anti-concentration after fixing the true integer area.
Changing every barrier by at most r costs at most ceil(r/2)/(B+1),
independently of the number of cuts and the other coordinates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Seed
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

theorem deficit_shift {d : ℕ} (v : ArrayPair d) (B r : ℕ) {b c : ℕ → ℕ}
    (h : ∀ k ≤ d, c k ≤ b k+r) :
    deficit v c B ≤ deficit v b B+r := by
  apply Finset.sup_le
  intro i hi
  have H := h (i+1) (mem_range.mp hi)
  have L := le_sup (f:=fun i => (B+cappedMass (i+1) v.1+b (i+1))-cappedMass (i+1) v.2) hi
  change _ ≤ deficit v b B at L
  omega

theorem conditional_shift_price {d : ℕ} (p : 0 < d) (q : Tilt) (v : ArrayPair d)
    (b c : ℕ → ℕ) (b0 : b 0 = 0) (c0 : c 0 = 0) (B r : ℕ)
    (h : ∀ k ≤ d, c k ≤ b k+r) :
    let μ := cond (pairLaw q d) (Set.range (place p v B))
    μ {w | gapTests b ⟨d,w⟩} ≤ μ {w | gapTests c ⟨d,w⟩} + (((r+1)/2 : ℕ):ℝ≥0∞)/(B+1:ℕ) := by
  intro μ
  change ProbabilityTheory.cond (pairLaw q d) (Set.range (place p v B)) {w | gapTests b ⟨d,w⟩} ≤
    ProbabilityTheory.cond (pairLaw q d) (Set.range (place p v B)) {w | gapTests c ⟨d,w⟩} + _
  rw [exact_threshold_price p q v b b0 B,exact_threshold_price p q v c c0 B]
  have H := deficit_shift v B r h
  have N : B+1-((deficit v b B+1)/2) ≤ (B+1-((deficit v c B+1)/2))+((r+1)/2) := by omega
  simp only [div_eq_mul_inv,←add_mul]
  gcongr; exact_mod_cast N

#print axioms conditional_shift_price
end KiwiLean.R007.Switch.Seed

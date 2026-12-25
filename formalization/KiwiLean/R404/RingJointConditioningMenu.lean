import KiwiLean.R404.RingConditioningCollar

/-! # One relative conditioning shoulder for both meshes

The two boards need not have comparable conditioning probabilities.
A lower bound at the innermost cutoff on each board alone suffices.
Within one common pair of adjacent radii the normalized laws of every
intermediate conditioning set give close prices to every event. -/

noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set MeasureTheory

private theorem factor_bound {a b c d h : ℝ} (ap : 0 < a) (bp : 0 < b)
    (ac : a ≤ c) (bd : b ≤ d) (p : c*d ≤ h*(a*b)) :
    c ≤ h*a ∧ d ≤ h*b := by
  constructor
  · apply le_of_mul_le_mul_right _ bp
    exact (mul_le_mul_of_nonneg_left bd (ap.le.trans ac)).trans (by simpa only [mul_assoc] using p)
  · apply le_of_mul_le_mul_left _ ap
    calc
      a*d ≤ c*d := mul_le_mul_of_nonneg_right ac (bp.le.trans bd)
      _ ≤ h*(a*b) := p
      _ = a*(h*b) := by ring

theorem two_board_relative_menu {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    (μ : Measure Ω) (ν : Measure Ψ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {l ε : ℝ} (lp : 0 < l) (ep : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ (A : ℕ → Set Ω) (B : ℕ → Set Ψ),
      Monotone A → Monotone B →
      (∀ j, MeasurableSet (A j)) → (∀ j, MeasurableSet (B j)) →
      l ≤ μ.real (A 0) → l ≤ ν.real (B 0) → ∃ j < k,
        (∀ H : Set Ω, A j ⊆ H → H ⊆ A (j+1) → ∀ E : Set Ω,
          |μ.real (A j ∩ E)/μ.real (A j) - μ.real (H ∩ E)/μ.real H| ≤ ε) ∧
        (∀ H : Set Ψ, B j ⊆ H → H ⊆ B (j+1) → ∀ E : Set Ψ,
          |ν.real (B j ∩ E)/ν.real (B j) - ν.real (H ∩ E)/ν.real H| ≤ ε) := by
  let h := 1+ε
  have hp : 1 < h := by dsimp [h];linarith
  obtain ⟨k,large,pos⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hp).eventually
    (Filter.eventually_ge_atTop (1/(l*l)))).and (Filter.eventually_gt_atTop 0)).exists
  refine ⟨k,pos,fun A B am bm aMeas bMeas a0 b0 => ?_⟩
  let f := fun j => μ.real (A j) * ν.real (B j)
  have f0 : l*l ≤ f 0 := mul_le_mul a0 b0 lp.le (lp.le.trans a0)
  have fk : f k ≤ 1 := by
    have a1 : μ.real (A k) ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq (by simp)
    have b1 : ν.real (B k) ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq (by simp)
    exact (mul_le_mul a1 b1 measureReal_nonneg zero_le_one).trans_eq (one_mul 1)
  have cap : f k ≤ h^k*f 0 := fk.trans (((div_le_iff₀ (mul_pos lp lp)).mp large).trans
    (mul_le_mul_of_nonneg_left f0 (pow_nonneg (zero_lt_one.trans hp).le k)))
  obtain ⟨j,jk,good⟩ := relative_collar pos (zero_lt_one.trans hp).le f cap
  have pa := lp.trans_le (a0.trans (measureReal_mono (am (Nat.zero_le j))))
  have pb := lp.trans_le (b0.trans (measureReal_mono (bm (Nat.zero_le j))))
  obtain ⟨left,right⟩ := factor_bound pa pb (measureReal_mono (am (Nat.le_succ j)))
    (measureReal_mono (bm (Nat.le_succ j))) good
  refine ⟨j,jk,?_,?_⟩
  · exact fun H sub hi E => price_near μ sub (aMeas j) pa ep.le
      ((measureReal_mono hi).trans left) E
  exact fun H sub hi E => price_near ν sub (bMeas j) pb ep.le
    ((measureReal_mono hi).trans right) E

#print axioms two_board_relative_menu
end KiwiLean.R404.RingTransfer


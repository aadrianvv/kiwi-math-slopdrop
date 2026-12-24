import KiwiLean.R007.ReserveTransfer

/-! # The prescribed low event survives the typical charge restriction -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Rate
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Moments
open scoped ENNReal NNReal Classical Topology

theorem charge_small {D : ℝ} (hd : 0 < D) :
    ∀ᶠ j : ℕ in atTop, ∀ {M : ℝ} (hM : 0 < M) {m : ℕ}, 0 < m →
      let μ := pairLaw (boltzTilt M hM) m
      let S := typical hM m (exp (time j / 4))
      μ.real Sᶜ ≤ tol ∧ μ.real Sᶜ ≤ exp (-(D*time j))/409600 := by
  obtain ⟨l,hl⟩ := exists_nat_gt (2*D)
  let k := 2*l
  have he : D < (k:ℝ)/4 := by unfold k; push_cast; linarith
  have hk : 2 ≤ k := Nat.mul_le_mul_left 2 (show 1 ≤ l by
    exact Nat.pos_of_ne_zero (by intro h; rw [h,Nat.cast_zero] at hl; linarith))
  have hh := plain he (2*prefixMomentConstant k)
  unfold Negligible at hh
  filter_upwards [hh.eventually (gt_mem_nhds (lt_min tol_pos
    (by norm_num : (0:ℝ) < 1/409600)))] with j hj
  intro M hM m hm μ S
  have hu : μ.real Sᶜ ≤ 2*prefixMomentConstant k * exp (-((k:ℝ)/4*time j)) := by
    apply (atypical_price hM hm (exp_pos _) hk (even_two_mul l)).trans_eq
    rw [←exp_nat_mul,show (k:ℝ)/4*time j = k*(time j/4) by ring,exp_neg]
    ring
  have hb := (mul_le_mul_of_nonneg_left hu (exp_pos (D*time j)).le).trans hj.le
  constructor
  · exact (le_mul_of_one_le_left measureReal_nonneg
      (one_le_exp_iff.mpr (mul_nonneg hd.le (time_nonneg j)))).trans (le_min_iff.mp hb).1
  rw [exp_neg]
  have h := (le_min_iff.mp hb).2
  apply le_of_mul_le_mul_left _ (exp_pos (D*time j))
  exact h.trans_eq (by field_simp)

theorem start_lower {θ D E : ℝ} (hθ : 0 < θ) (hD : 0 < D)
    (pref : StationaryPrefactor θ D) (he : θ < E) {N : ℕ} (hN : 0 < N) :
    ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, (2:ℝ)^span N j ≤ temperature n →
      let m := 2^span N j
      let R := exp (time j/4)
      let x := buffer (temperature n) N j / 2
      (pairLaw (originalTilt n) m).real (typical (temperature_pos n) m R)ᶜ ≤ tol ∧
        exp (-((E*N+2)*time j))/409600 ≤ startPrice n m R x := by
  have hp := hθ.trans he
  filter_upwards [all_low_lower hθ hD pref he hN,
    charge_small (show 0 < E*(N:ℝ)+2 by positivity)] with j hj hc
  intro n hn m R x
  let μ := pairLaw (originalTilt n) m
  let A := typical (temperature_pos n) m R
  let B := fullCuts m (buffer (temperature n) N j)
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨ht,hu⟩ := hc (temperature_pos n) hm
  refine ⟨ht,?_⟩
  have hb : exp (-((E*N+2)*time j))/204800 ≤ μ.real B := hj _ _ hn
  have hi : B ⊆ starts n m R x ∪ Aᶜ := by
    intro u h
    by_cases h' : u ∈ A
    · left
      unfold starts x
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact ⟨h,h'⟩
    exact Or.inr h'
  have hf : μ.real B ≤ startPrice n m R x + μ.real Aᶜ :=
    (measureReal_mono hi).trans (measureReal_union_le _ _)
  change μ.real Aᶜ ≤ _ at hu
  linarith only [hb,hf,hu]

#print axioms start_lower
end KiwiLean.R007.Switch.Low.Rate

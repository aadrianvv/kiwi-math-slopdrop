import KiwiLean.R033.ExteriorCompletion
import KiwiLean.R033.WindowStationaryComparison

/-! The exact single-window price, divided by the stationary price at
the same logarithmic horizon, converges to a positive constant. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem exterior_stationary_ratio (F : FBM.{0} (1/2)) (G : PathLaw stationary)
    {l : ℕ → ℝ} {K : ℕ → ℕ} (wide : ∀ n, l n ≤ reverseClock 0 1)
    (cover : ∀ n, reverseClock 0 (K n) ≤ l n) (grow : Tendsto l atTop atBot) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => exteriorPrice F (l n) (K n) 0 /
      survival G.samples G.μ (-l n)) atTop (𝓝 c) := by
  let Z := fun n => exteriorPrice F (l n) (K n) 0
  have zp (n) : 0 < Z n := reverseWindow_mass F (wide n) (cover n)
    continuous_const (fun _ _ => le_rfl)
  let v := fun n w => exteriorPrice F (l n) (K n) (exteriorPerturbation G w)
  let u := fun n w => v n w / Z n
  have mu (n) : Measurable (u n) :=
    (exterior_restoration F G (wide n) (cover n)).1.div_const _
  obtain ⟨C,cp,upper⟩ := exterior_ratio_upper
  have bound (n) (w : G.Ω) (k : ℕ) (hw : w ∈ exteriorEnvelope G k) :
      ‖u n w‖ ≤ exp (C*k) := by
    have pos : 0 ≤ u n w := div_nonneg measureReal_nonneg (zp n).le
    rw [Real.norm_eq_abs,abs_of_nonneg pos]
    apply (div_le_iff₀ (zp n)).mpr
    exact upper F (wide n) (cover n) (Nat.cast_nonneg k) _ (exteriorPerturbation_cont ..)
      (fun t ht => (le_abs_self _).trans (exteriorPerturbation_band G (Nat.cast_nonneg k) hw t ht))
  obtain ⟨c,lim⟩ := exterior_dominated F G cp u mu bound (fun w k hw =>
    exterior_ratio_limit F wide cover grow (Nat.cast_nonneg k) (exteriorPerturbation_cont G w)
      (exteriorPerturbation_band G (Nat.cast_nonneg k) hw))
  have ratio : Tendsto (fun n => survival G.samples G.μ (-l n) / Z n) atTop (𝓝 c) := by
    apply lim.congr
    intro n
    unfold u v
    rw [integral_div,(exterior_restoration F G (wide n) (cover n)).2]
  obtain ⟨b,bp,compare⟩ := window_stationary_comparison G
  have low : 0 < c := by
    apply bp.trans_le
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ratio
    apply Eventually.of_forall
    intro n
    obtain ⟨Q,rep⟩ := exterior_price_rep F (wide n) (cover n)
    have H := (compare (exp_pos _) (reverseWindow_band (wide n)) Q).1
    simp only [log_exp,zero_sub] at H
    apply (le_div_iff₀ (zp n)).mpr
    unfold Z
    rw [rep 0 continuous_const]
    exact H
  refine ⟨c⁻¹,inv_pos.mpr low,(ratio.inv₀ low.ne').congr ?_⟩
  intro n
  exact inv_div ..

#print axioms exterior_stationary_ratio
end KiwiLean.R033

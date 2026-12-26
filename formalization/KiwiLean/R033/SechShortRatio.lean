import KiwiLean.R033.SechLoss

/-! The relative survival probability is continuous under vanishing changes of a growing horizon. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff



theorem sech_antitone (G : PathLaw stationary) : Antitone (survival G.samples G.μ) :=
  fun _ _ h => measureReal_mono (fun _ hz t ht => hz t ⟨ht.1,ht.2.trans h⟩)

theorem sech_short_ratio (G : PathLaw stationary) {s t : ℕ → ℝ}
    (big : Tendsto s atTop atTop) (le : ∀ n, s n ≤ t n)
    (small : Tendsto (fun n => t n-s n) atTop (𝓝 0)) :
    let p := survival G.samples G.μ
    Tendsto (fun n => p (s n) / p (t n)) atTop (𝓝 1) := by
  intro p
  apply Metric.tendsto_atTop.mpr
  intro ε ep
  have one : 0 < p 1 := sech_survival_pos G zero_le_one
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(ε*p 1))
  have bound : 1 < ((k:ℝ)+1) * (ε*p 1) :=
    (div_lt_iff₀ (mul_pos ep one)).mp (hk.trans (lt_add_one _))
  have near := small.const_mul ((k:ℝ)+1)
  rw [mul_zero] at near
  apply eventually_atTop.1
  filter_upwards [big.eventually_ge_atTop 1,near.eventually_le_const zero_lt_one] with n nn tiny
  let h := t n - s n
  have hp : 0 ≤ h := sub_nonneg.mpr (le n)
  change ((k:ℝ)+1)*h ≤ 1 at tiny
  have eq : s n+h = t n := by unfold h; ring
  have tp : 0 < p (t n) := sech_survival_pos G (zero_le_one.trans (nn.trans (le n)))
  have time : (k:ℝ)*h ≤ s n := by linarith
  have shift : p (s n - k*h) * p 1 ≤ p (t n) :=
    (sech_supermul G (sub_nonneg.mpr time) zero_le_one).trans
      (sech_antitone G (by linarith))
  have loss : ((k:ℝ)+1) * (p (s n) - p (t n)) ≤ p (s n-k*h) := by
    have e := sech_loss_sum G k hp time
    dsimp only at e
    rw [eq] at e
    exact e.trans (sub_le_self _ tp.le)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr
    ((one_le_div tp).mpr (sech_antitone G (le n))))]
  rw [sub_lt_iff_lt_add,div_lt_iff₀ tp]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((k:ℝ)+1)*p 1 by positivity)
  linarith only [mul_le_mul_of_nonneg_right loss one.le,shift,mul_lt_mul_of_pos_right bound tp]

#print axioms sech_short_ratio
end KiwiLean.R033

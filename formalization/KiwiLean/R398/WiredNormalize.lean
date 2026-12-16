import KiwiLean.R398.WiredRelative

/-!
# Cancellation and absolute normalization from the wired estimates

The conditioning probability cancels in
  ρᵃ π = (π / P(reach)) · ρᵃ E[Z] / (E[Z] / P(reach)).
Taking logarithms keeps all four errors additive. This closes the
deduction of (19) and the site prefactor, conditional on the specified
earlier estimates in WiredPower.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Filter Set Real
open scoped Topology
noncomputable section

theorem log_weight {h : ℝ → ℝ} {U : Set Site} {ℓ : ℝ} (u : Domain U)
    (lp : 1 ≤ ℓ) (mp : 0 < testMass h U ℓ) (sp : 0 < condSmooth h U ℓ) :
    log (weight U) = log (condArm U ℓ) + log (testMass h U ℓ) - log (condSmooth h U ℓ) := by
  have ap := condArm_pos u lp
  have eq : weight U = condArm U ℓ * testMass h U ℓ / condSmooth h U ℓ := by
    rw [test_factor h u lp,← mul_assoc, mul_div_cancel_right₀ _ sp.ne',weight,condArm]
    have p := reachProb_pos u lp
    field_simp
  rw [eq,log_div (mul_pos ap mp).ne' sp.ne',log_mul ap.ne' mp.ne']

def errorFactor (k K : ℝ) : ℝ := K + K^2 + 2*K^2/k

theorem WiredAt.ratio {h : ℝ → ℝ} {U V : Set Site} {ℓ k K x : ℝ}
    (data : WiredAt h k K ℓ x U V) (win : Window h) (u : Domain U) (v : Domain V)
    (ru : 0 < radius U) (rv : 0 < radius V) (kp : 0 < k) (Kp : 1 ≤ K)
    (xp : 0 < x) (small : errorFactor k K * x ≤ 1/8) :
    |weight U / weight V - 1| ≤ 16 * errorFactor k K * x := by
  have pp := zero_lt_one.trans_le Kp
  have a : 0 ≤ K^2 * x := by positivity
  have b : 0 ≤ (2*K^2/k) * x := by positivity
  have c := mul_pos pp xp
  have sum : K*x + K^2*x + (2*K^2/k)*x = errorFactor k K * x := by
    unfold errorFactor
    ring
  have tiny : K*x ≤ 1/2 := by linarith
  have s : x ≤ 1 := by linarith [mul_le_mul_of_nonneg_right Kp xp.le]
  have lp := data.large
  have base := mul_pos kp (rpow_pos_of_pos (zero_lt_one.trans_le lp) armExponent)
  obtain ⟨mu,su⟩ := test_positive u ru lp kp tiny data.test_left
  obtain ⟨mv,sv⟩ := test_positive v rv lp kp tiny data.test_right
  have lu := log_ratio mu base tiny data.test_left
  have lv := log_ratio mv base tiny data.test_right
  have la := log_ratio (condArm_pos u lp) (condArm_pos v lp)
    (by linarith) (data.arm_ratio u v pp xp s)
  have ls := log_ratio su sv (by linarith) (data.smooth_ratio win u v rv kp pp xp tiny)
  have wp := weight_pos u ru
  have wq := weight_pos v rv
  have change : |log (weight U / weight V) - 0| ≤ 8 * (errorFactor k K * x) := by
    rw [log_div wp.ne' wq.ne',log_weight u lp mu su,log_weight v lp mv sv]
    apply abs_le.mpr
    obtain ⟨l₁,u₁⟩ := abs_le.mp lu
    obtain ⟨l₂,u₂⟩ := abs_le.mp lv
    obtain ⟨l₃,u₃⟩ := abs_le.mp la
    obtain ⟨l₄,u₄⟩ := abs_le.mp ls
    constructor <;> linarith
  have endpt := exp_ratio (div_pos wp wq) (by linarith only [small]) change
  rw [exp_zero] at endpt
  linarith only [endpt]

theorem ratio_of_wired {η : ℝ} (ep : 0 < η) (data : WiredPower η) : RatioPower η := by
  obtain ⟨h,k,γ,K,R₀,win,kp,_,_,Kp,step⟩ := data
  have pp := zero_lt_one.trans_le Kp
  have fp : 0 < errorFactor k K := by unfold errorFactor;positivity
  have t : Tendsto (fun r : ℝ => errorFactor k K * r^(-η)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop ep).const_mul (errorFactor k K)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (t.eventually
    (ge_mem_nhds (show (0:ℝ) < 1/8 by norm_num)))
  refine ⟨16 * errorFactor k K,max (max N R₀) 1,by positivity,?_⟩
  intro U V u v large lo hi
  obtain ⟨big,high⟩ := max_le_iff.mp large
  obtain ⟨big,start⟩ := max_le_iff.mp big
  have rp := zero_lt_one.trans_le high
  exact (step U V u v start lo hi).ratio win u v rp (by linarith) kp Kp
    (rpow_pos_of_pos rp _) (hN _ big)

theorem absolute_of_wired {η : ℝ} (ep : 0 < η) (data : WiredPower η) :
    ∃ c : ℝ, 0 < c ∧ UniformPrefactor c η ∧ DiskPrefactor c (min η 1) ∧
      Tendsto (fun r : ℝ => r ^ armExponent * diskProb r) atTop (𝓝 c) :=
  absolute_of_ratio ep (ratio_of_wired ep data)

end
end KiwiLean.R398.Arm

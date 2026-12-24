import KiwiLean.S0006.Dec23PhysicalSlope

/-! The quotient of two scalar integrals is the actual sampled second moment
or fourth moment, with its finite-dimensional inverse-radius factor. -/
namespace KiwiLean.S0006.Quartic
open Filter MeasureTheory Real Set Metric WithLp
open scoped Topology ENNReal
noncomputable section

def slopeMoment (n j : ℕ) (k : ℝ) : ℝ :=
  let F := EuclideanSpace ℝ (Fin (n-1))
  ∫ p : ℝ × F, (scaledSlope n p)^(2*j) ∂uniformIn (physicalBody F (alphaN n k))

/-- Unscaled second moment used by the inverse-Gram trace estimate. -/
def rawSecond (n : ℕ) (k : ℝ) : ℝ :=
  let F := EuclideanSpace ℝ (Fin (n-1))
  ∫ p : ℝ × F, (p.1/‖p.2‖)^2 ∂uniformIn (physicalBody F (alphaN n k))

lemma slopeMoment_one_eq (n : ℕ) (k : ℝ) : slopeMoment n 1 k = sqrt n * rawSecond n k := by
  let F := EuclideanSpace ℝ (Fin (n-1))
  have he (p : ℝ × F) : (scaledSlope n p)^2 = sqrt n*(p.1/‖p.2‖)^2 := by
    rw [scaledSlope,mul_div_assoc,mul_pow,scale_sq]
  unfold slopeMoment rawSecond
  simp only [Nat.mul_one,he,integral_const_mul]

theorem slopeMoment_eq {n j : ℕ} (hn : 16≤n) (hj : j≤2) {k : ℝ} (hk : k∈Icc 0 1) :
    slopeMoment n j k =
      (((n:ℝ)-1)/((n:ℝ)-1-2*j)) * (∫ u, kernel n j k u)/(∫ u, kernel n 0 k u) := by
  let F := EuclideanSpace ℝ (Fin (n-1))
  let : Nonempty (Fin (n-1)) := ⟨⟨0,by omega⟩⟩
  have hd : Module.finrank ℝ F+1=n := by simp [F]; omega
  have hc : (Module.finrank ℝ F:ℝ)+1=(n:ℝ) := by exact_mod_cast hd
  have hp : 0<scale n := sqrt_pos.2 (sqrt_pos.2 (Nat.cast_pos.2 (by omega)))
  have hv : 0<volume.real (ball (0:F) 1) := by
    exact ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  change (∫ p : ℝ × F, (scaledSlope n p)^(2*j) ∂uniformIn _) = _
  rw [uniformIn,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,←measureReal_def,
      physicalVolume hn hd hk,unnormalized_slope_moment hn hd hj hk]
  unfold transverseFactor
  rw [show (Module.finrank ℝ F:ℝ)=(n:ℝ)-1 by linarith]
  by_cases hz : (∫ u, kernel n 0 k u)=0
  · simp [hz]
  · have hn' : 16 ≤ (n:ℝ) := by exact_mod_cast hn
    have hj' : (j:ℝ)≤2 := by exact_mod_cast hj
    have hm : (n:ℝ)-1-2*j≠0 := by linarith
    field_simp [hv.ne',hp.ne',hz,hm]

theorem slope_moment_limit {ks : ℕ → ℝ} {k : ℝ} (hks : Tendsto ks atTop (𝓝 k))
    (hbound : ∀ᶠ n in atTop, ks n∈Icc 0 1) {j : ℕ} (hj : j≤2) :
    Tendsto (fun n => slopeMoment n j (ks n)) atTop (𝓝 ((∫ u, limitKernel j k u)/(∫ u, limitKernel 0 k u))) := by
  have hdinf : Tendsto (fun n : ℕ => (n:ℝ)-1) atTop atTop :=
    by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_natCast_atTop_atTop
  have hinv := tendsto_inv_atTop_zero.comp hdinf
  have hr : Tendsto (fun n : ℕ => ((n:ℝ)-1)/((n:ℝ)-1-2*j)) atTop (𝓝 1) := by
    have hfrac : Tendsto (fun n : ℕ => (1:ℝ)-2*j*((n:ℝ)-1)⁻¹) atTop (𝓝 1) := by
      simpa only [Function.comp_apply,mul_zero,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub (hinv.const_mul (2*(j:ℝ)))
    have hh := hfrac.inv₀ one_ne_zero
    rw [inv_one] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (16:ℕ)] with n hn
    have : 16 ≤ (n:ℝ) := by exact_mod_cast hn
    field_simp [show (n:ℝ)-1≠0 by linarith]
  have hh := hr.mul (normalized_integrals_tendsto hks hbound hj)
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (16:ℕ),hbound] with n hn hk
  rw [slopeMoment_eq hn hj hk]; ring

lemma limit_moment_pos (j : ℕ) {k : ℝ} (hk : k≤1) :
    0 < (∫ u, limitKernel j k u)/(∫ u, limitKernel 0 k u) := by
  apply div_pos _ (normalization_pos hk)
  refine integral_pos_of_integrable_nonneg_nonzero (x:=(1:ℝ)) (limitKernel_continuous j _)
    (limit_integrable j hk) (fun u => mul_nonneg (even_pow_nonneg u j) (exp_pos _).le) ?_
  simp [limitKernel]

/-- The nonzero limiting physical second moment forces actual L² finiteness,
not just convergence of totalized Bochner integrals. -/
theorem eventually_integrable_slope_sq {ks : ℕ → ℝ} {a : ℝ} (hks : Tendsto ks atTop (𝓝 a))
    (hb : ∀ᶠ n in atTop, ks n ∈ Icc 0 1) : ∀ᶠ n in atTop,
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin (n-1)) => (p.1/‖p.2‖)^2)
      (uniformIn (physicalBody _ (alphaN n (ks n)))) := by
  have ha := isClosed_Icc.mem_of_tendsto hks hb
  have hpos := (slope_moment_limit (j:=1) hks hb (by decide)).eventually
    (eventually_gt_nhds (limit_moment_pos 1 ha.2))
  filter_upwards [hpos] with n hn
  apply Integrable.of_integral_ne_zero
  intro hz
  change rawSecond n (ks n) = 0 at hz
  change 0 < slopeMoment n 1 (ks n) at hn
  rw [slopeMoment_one_eq,hz,mul_zero] at hn
  exact (lt_irrefl _ hn)

#print axioms slope_moment_limit
end
end KiwiLean.S0006.Quartic

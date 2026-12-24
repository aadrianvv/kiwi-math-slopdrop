import KiwiLean.S0006.Dec23QuarticKernel

/-! Uniform integrability and convergence of the normalization and the two
even moment numerators in the quartic crossover window. The majorant and all
cutoffs are uniform over the parameter interval [0,1]. -/
namespace KiwiLean.S0006.Quartic
open Filter MeasureTheory Real Set
open scoped Topology
noncomputable section

def majorant (j : ℕ) (u : ℝ) : ℝ := exp 256 * (u^(2*j) * exp (-u^2))

lemma even_pow_nonneg (u : ℝ) (j : ℕ) : 0 ≤ u^(2*j) := by
  rw [pow_mul]; positivity

lemma majorant_integrable (j : ℕ) : Integrable (majorant j) := by
  unfold majorant
  have hh := integrable_rpow_mul_exp_neg_mul_sq (b:=1) zero_lt_one
    (s:=((2*j:ℕ):ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) (2*j)])
  simpa only [Real.rpow_natCast,neg_mul,one_mul] using hh.const_mul (exp 256)

lemma alpha_bounds {n : ℕ} (hn : 16≤n) {k : ℝ} (hk : k ∈ Icc 0 1) :
    1/2 ≤ alphaN n k ∧ alphaN n k ≤ 3/4 := by
  have hn' : 16 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : (4:ℝ) ≤ sqrt n := (le_sqrt (by norm_num) (by positivity)).2 (by linarith)
  have hp : 0<sqrt n := by linarith
  have hdiv : k/sqrt n ≤ 1/4 := (div_le_iff₀ hp).2 (by linarith [hk.2])
  unfold alphaN; constructor
  · linarith [div_nonneg hk.1 hp.le]
  · linarith

lemma coeff_lower {n : ℕ} (hn : 16≤n) {k : ℝ} (hk : k ∈ Icc 0 1)
    {u : ℝ} (hr : 0 < rad n k u) : 1/64 ≤ coeff n k u := by
  let a := alphaN n k
  let z := u/scale n
  obtain ⟨hl,hu⟩ := alpha_bounds hn hk
  have ha : 1/2≤a := hl
  have ha' : a≤3/4 := hu
  have hab : 0≤a := by linarith
  have ha1 : a<1 := by linarith
  have hz : |z|≤1/(1-a) := (crossover_nonempty_iff a z hab ha1).1 hr.le
  have hii : 1/(1-a)≤4 := (div_le_iff₀ (by linarith : 0<1-a)).2 (by linarith)
  have haz : |z|≤4 := hz.trans hii
  have hz2 : z^2≤16 := by nlinarith [sq_abs z, sq_nonneg (4-|z|), mul_self_le_mul_self (abs_nonneg z) haz]
  have hs7 : sqrt (1+4*a*z^2)≤7 := (sqrt_le_left (by norm_num)).2 (by nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sq_nonneg z)])
  have hs := sqrt_nonneg (1+4*a*z^2)
  change 1/64 ≤ 4*a^2/(1+sqrt (1+4*a*z^2))^2
  apply (le_div_iff₀ (by positivity)).2
  nlinarith [mul_self_le_mul_self (by linarith : 0≤1+sqrt (1+4*a*z^2)) (show 1+sqrt (1+4*a*z^2) ≤ 8 by linarith),
    mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/2) ha]

lemma exponent_upper {n j : ℕ} (hn : 16≤n) (hj : j≤2) {k : ℝ} (hk : k∈Icc 0 1)
    {u : ℝ} (hr : 0<rad n k u) :
    qpow n j *log (rad n k u) ≤ 256-u^2 := by
  have hn' : 16 ≤ (n:ℝ) := by exact_mod_cast hn
  have hj' : (j:ℝ)≤2 := by exact_mod_cast hj
  have hnp : (0:ℝ)<n := by linarith
  have hq1 : (n:ℝ)/4 ≤ qpow n j := by unfold qpow; linarith
  have hq2 : qpow n j ≤ (n:ℝ)/2 := by unfold qpow; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hQ : 1/4 ≤ qpow n j / n := (le_div_iff₀ hnp).2 (by linarith)
  have hQ' : qpow n j / n ≤ 1/2 := (div_le_iff₀ hnp).2 (by linarith)
  have hQp : 0≤qpow n j/n := by linarith
  have hq0 : 0≤qpow n j := by linarith
  have hquad : (qpow n j/n)*(2*k*u^2) ≤ u^2 := by
    have := mul_le_mul hQ' hk.2 hk.1 (by norm_num : (0:ℝ)≤1/2)
    nlinarith [mul_nonneg (show 0≤ 1/2 - qpow n j/n*k by nlinarith) (sq_nonneg u)]
  have hquart : u^4/256 ≤ (qpow n j/n)*(coeff n k u*u^4) := by
    have hh := mul_le_mul hQ (coeff_lower hn hk hr) (by norm_num : (0:ℝ)≤1/64) hQp
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (pow_nonneg (sq_nonneg u) 2)]
  calc
    _ ≤ qpow n j * (rad n k u-1) := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hr) hq0
    _ = (qpow n j/n)*(2*k*u^2-coeff n k u*u^4) := by
      rw [←rad_expand (show 0<n by omega) k u]
      field_simp [hnp.ne']
    _ ≤ u^2 - u^4/256 := by linarith
    _ ≤ _ := by nlinarith [sq_nonneg (u^2-256)]

lemma kernel_measurable (n j : ℕ) (k : ℝ) : Measurable (kernel n j k) := by
  unfold kernel rad crossRadiusSq
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const

lemma limitKernel_continuous (j : ℕ) (k : ℝ) : Continuous (limitKernel j k) := by
  unfold limitKernel; fun_prop

lemma kernel_majorized {n j : ℕ} (hn : 16≤n) (hj : j≤2) {k : ℝ} (hk : k∈Icc 0 1)
    (u : ℝ) : ‖kernel n j k u‖ ≤ majorant j u := by
  have hh := even_pow_nonneg u j
  unfold kernel majorant
  split_ifs with h
  · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hh (exp_pos _).le)]
    calc
      _ ≤ u^(2*j)*exp (256-u^2) := mul_le_mul_of_nonneg_left (exp_le_exp.2 (exponent_upper hn hj hk h)) hh
      _ = _ := by rw [sub_eq_add_neg,exp_add]; ring
  · rw [norm_zero]; positivity

lemma limit_majorized (j : ℕ) {k : ℝ} (hk : k≤1) (u : ℝ) :
    ‖limitKernel j k u‖ ≤ majorant j u := by
  have hh := even_pow_nonneg u j
  unfold limitKernel majorant
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hh (exp_pos _).le)]
  calc
    _ ≤ u^(2*j)*exp (256-u^2) := by
      apply mul_le_mul_of_nonneg_left _ hh
      apply exp_le_exp.2
      nlinarith [sq_nonneg (u^2-8), mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg u)]
    _ = _ := by rw [sub_eq_add_neg,exp_add]; ring

theorem limit_integrable (j : ℕ) {k : ℝ} (hk : k≤1) : Integrable (limitKernel j k) :=
  (majorant_integrable j).mono' (limitKernel_continuous j _).aestronglyMeasurable
    (ae_of_all _ (limit_majorized j hk))

theorem normalization_pos {k : ℝ} (hk : k≤1) : 0 < ∫ u, limitKernel 0 k u := by
  refine integral_pos_of_integrable_nonneg_nonzero (x:=(0:ℝ)) (limitKernel_continuous 0 k)
    (limit_integrable 0 hk) (fun u => ?_) ?_
  · simp [limitKernel, (exp_pos _).le]
  · simp [limitKernel]

theorem integrals_tendsto {ks : ℕ → ℝ} {k : ℝ} (hks : Tendsto ks atTop (𝓝 k))
    (hbound : ∀ᶠ n in atTop, ks n∈Icc 0 1) {j : ℕ} (hj : j≤2) :
    Tendsto (fun n => ∫ u, kernel n j (ks n) u) atTop (𝓝 (∫ u, limitKernel j k u)) := by
  refine tendsto_integral_filter_of_dominated_convergence (majorant j)
    (.of_forall fun n => (kernel_measurable n j _).aestronglyMeasurable) ?_
    (majorant_integrable j) (ae_of_all _ (pointwise hks j))
  filter_upwards [eventually_ge_atTop (16:ℕ),hbound] with n hn hk
  exact ae_of_all _ (kernel_majorized hn hj hk)

theorem normalized_integrals_tendsto {ks : ℕ → ℝ} {k : ℝ} (hks : Tendsto ks atTop (𝓝 k))
    (hbound : ∀ᶠ n in atTop, ks n∈Icc 0 1) {j : ℕ} (hj : j≤2) :
    Tendsto (fun n => (∫ u, kernel n j (ks n) u)/(∫ u, kernel n 0 (ks n) u)) atTop
      (𝓝 ((∫ u, limitKernel j k u)/(∫ u, limitKernel 0 k u))) := by
  have hk := isClosed_Icc.mem_of_tendsto hks hbound
  exact (integrals_tendsto hks hbound hj).div (integrals_tendsto hks hbound (j:=0) (by decide)) (normalization_pos hk.2).ne'

end
end KiwiLean.S0006.Quartic

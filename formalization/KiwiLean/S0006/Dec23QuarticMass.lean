import KiwiLean.S0006.Dec23PhysicalSlope

/-! Uniform lower bound on the normalization in the whole near-critical
window, not only along convergent sequences of parameters. -/
namespace KiwiLean.S0006.Quartic
open Filter MeasureTheory Real Set Metric
open scoped Topology
noncomputable section

lemma coeff_upper {n : ℕ} (hn : 16≤n) {k : ℝ} (hk : k∈Icc 0 1) (u : ℝ) :
    coeff n k u≤1 := by
  let a := alphaN n k
  let z := u/scale n
  obtain ⟨hl,hu⟩ := alpha_bounds hn hk
  have ha0 : (0:ℝ)≤a := by dsimp [a]; linarith
  have ha1 : a≤1 := by dsimp [a]; linarith
  have hs : 1≤sqrt (1+4*a*z^2) := (le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [mul_nonneg ha0 (sq_nonneg z)])
  change 4*a^2/(1+sqrt (1+4*a*z^2))^2≤1
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [mul_self_le_mul_self ha0 ha1, sq_nonneg (sqrt (1+4*a*z^2)-1)]

lemma kernel_lower_local {n : ℕ} (hn : 16≤n) {k : ℝ} (hk : k∈Icc 0 1)
    {u : ℝ} (hu : |u|≤1/2) : 3/4≤kernel n 0 k u := by
  have hn' : 16 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnp : (0:ℝ)<n := by linarith
  have hquad : u^2≤1/4 := by nlinarith [mul_self_le_mul_self (abs_nonneg u) hu,sq_abs u]
  have hquart : u^4≤1/16 := by nlinarith [mul_self_le_mul_self (sq_nonneg u) hquad]
  have hbase := rad_expand (show 0<n by omega) k u
  have hco := coeff_upper hn hk u
  have hinc : -(1/4:ℝ) ≤ (n:ℝ)*(rad n k u-1) := by
    nlinarith [mul_nonneg hk.1 (sq_nonneg u),mul_nonneg (sub_nonneg.mpr hco) (pow_nonneg (sq_nonneg u) 2)]
  have he : 1-(1/4:ℝ)/n ≤ rad n k u := by
    have := (div_le_iff₀ hnp).2 (show -(1/4:ℝ)≤(rad n k u-1)*n by linarith)
    rw [neg_div] at this; linarith
  let b := 1-(1/4:ℝ)/n
  have hb₀ : 0<b := by
    dsimp [b]; have := (div_lt_iff₀ hnp).2 (show (1/4:ℝ)<1*n by linarith); linarith
  have hb₁ : b≤1 := sub_le_self _ (div_nonneg (by norm_num) hnp.le)
  have hq : 0≤qpow n 0 := by unfold qpow; simp; linarith
  have hqn : qpow n 0 ≤ (n:ℝ) := by unfold qpow; simp; linarith
  have hBern := one_add_mul_sub_le_pow (show -1≤b by linarith) n
  have hbpow : 3/4 ≤ b^n := by
    have heq : 1+(n:ℝ)*(b-1)=3/4 := by
      dsimp [b]; field_simp [hnp.ne']; ring
    rwa [heq] at hBern
  have hrp := hb₀.trans_le he
  rw [kernel,ite_eq_left hrp, Nat.mul_zero,pow_zero,one_mul, mul_comm,←Real.rpow_def_of_pos hrp]
  exact hbpow.trans (by
    rw [←Real.rpow_natCast]
    exact (rpow_le_rpow_of_exponent_ge hb₀ hb₁ hqn).trans (rpow_le_rpow hb₀.le he hq))

theorem normalization_lower {n : ℕ} (hn : 16≤n) {k : ℝ} (hk : k∈Icc 0 1) :
    3/4 ≤ ∫ u, kernel n 0 k u := by
  let I := Icc (-(1/2):ℝ) (1/2)
  have hi : Integrable (kernel n 0 k) := (majorant_integrable 0).mono' (kernel_measurable n 0 k).aestronglyMeasurable
    (ae_of_all _ (kernel_majorized (j:=0) hn (by decide) hk))
  have hle : (∫ _ : ℝ in I, (3/4:ℝ)) ≤ ∫ u in I, kernel n 0 k u := by
    apply setIntegral_mono_on (s:=I) (integrableOn_const (measure_Icc_lt_top.ne)) hi.integrableOn measurableSet_Icc
    intro x hx
    apply kernel_lower_local hn hk
    exact abs_le.mpr (show -(1/2:ℝ)≤x ∧ x≤1/2 from hx)
  have hnn : ∀u, 0≤kernel n 0 k u := by
    intro u; unfold kernel; split_ifs <;> simp [(exp_pos _).le]
  have hI : (∫ _ : ℝ in I, (3/4:ℝ))=3/4 := by
    norm_num [I,setIntegral_const,Real.volume_real_Icc_of_le (by norm_num : -(1/2:ℝ)≤1/2)]
  rw [← hI]; exact hle.trans (setIntegral_le_integral hi (ae_of_all _ hnn))

lemma normalization_upper {n : ℕ} (hn : 16≤n) {k : ℝ} (hk : k∈Icc 0 1) :
    (∫ u, kernel n 0 k u) ≤ ∫ u, majorant 0 u := by
  have hi : Integrable (kernel n 0 k) := (majorant_integrable 0).mono' (kernel_measurable n 0 k).aestronglyMeasurable
    (ae_of_all _ (kernel_majorized (j:=0) hn (by decide) hk))
  apply integral_mono hi (majorant_integrable 0)
  intro x; exact (le_abs_self _).trans (kernel_majorized hn (by decide) hk x)

theorem physicalVolume_bounds {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
    {n : ℕ} (hn : 16≤n) (hd : Module.finrank ℝ F+1=n) {k : ℝ} (hk : k∈Icc 0 1) :
    (3/4) * (volume.real (ball (0:F) 1)/scale n) ≤ volume.real (physicalBody F (alphaN n k)) ∧
    volume.real (physicalBody F (alphaN n k)) ≤
      (∫ u, majorant 0 u) * (volume.real (ball (0:F) 1)/scale n) := by
  rw [physicalVolume hn hd hk]
  have hscale : 0≤scale n := sqrt_nonneg _
  have hf : 0≤volume.real (ball (0:F) 1)/scale n := div_nonneg ENNReal.toReal_nonneg hscale
  constructor
  · rw [mul_comm (3/4:ℝ)]; exact mul_le_mul_of_nonneg_left (normalization_lower hn hk) hf
  · rw [mul_comm (∫ u, majorant 0 u)]; exact mul_le_mul_of_nonneg_left (normalization_upper hn hk) hf

#print axioms physicalVolume_bounds
end
end KiwiLean.S0006.Quartic

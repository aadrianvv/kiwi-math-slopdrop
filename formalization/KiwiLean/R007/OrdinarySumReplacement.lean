import KiwiLean.R007.OrdinarySumSensor

/-! Uniform, retained-probability replacement for a true two-wing area
sum by a scalar of fixed limiting law, jointly with the original sampler. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology RealInnerProductSpace

theorem permanent_sum_replacement {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P)
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {δ ε : ℝ} (dp : 0 < δ) (ep : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (hm : 0 < m) {M : ℝ} (mp : 0 < M) (lim : (m:ℝ) ≤ M)
    {ι : Type} [Countable ι] {T : ℝ} (t h : ι → ℝ) (_T1 : 1 ≤ T) (_length : log ((m : ℝ)+1) ≤ T)
    (_times : ∀ i, t i ∈ Set.Icc 0 T) (_levels : ∀ i, 0 ≤ h i),
    let A := {z : Ω | ∀ i, J (interior T (t i)) z ≤ h i}
    let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms m)
    Q.real {z | δ < |wingTotal M mp (permanentGibbsPair J hm mp lim z).swap -
      sqrt 2 * (sumRead J m M z.1.2 / sqrt M)|} ≤ P.real A * ε := by
  obtain ⟨C,_,S⟩ := permanent_sum_price J law 48 le_rfl
  have E := (macro_relative_rate 48 (by norm_num) C 1 zero_le_one).eventually (gt_mem_nhds ep)
  have D := macro_ceiling_disappears.eventually (gt_mem_nhds dp)
  filter_upwards [E,D] with m small close
  intro hm M mp lim ι _ T t h T1 length times levels A Q
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  have cm : 0 < macroCeiling m := rpow_pos_of_pos pm _
  have bound := S hm mp lim t h T1 length times levels cm
  have down : 2*((Nat.log 2 m:ℝ)+1)*macroCeiling m ≤ δ * sqrt M :=
    ((div_lt_iff₀ (sqrt_pos.mpr pm)).mp close).le.trans
       (mul_le_mul_of_nonneg_left (sqrt_le_sqrt lim) dp.le)
  refine (measureReal_mono ?_ (measure_ne_top Q _)).trans
    (bound.trans (mul_le_mul_of_nonneg_left small.le measureReal_nonneg))
  intro z bad
  have H := mul_lt_mul_of_pos_right bad (sqrt_pos.mpr mp)
  rw [← abs_of_pos (sqrt_pos.mpr mp), ← abs_mul, sub_mul, mul_assoc,
    abs_of_pos (sqrt_pos.mpr mp), div_mul_cancel₀ _ (sqrt_pos.mpr mp).ne'] at H
  exact down.trans_lt H

theorem sum_sensor_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P)
    {m : ℕ → ℕ} {M : ℕ → ℝ} {θ δ ε : ℝ}
    (ml : Tendsto m atTop atTop) (mp : ∀ n, 0 < M n)
    (cap : ∀ᶠ n in atTop, (m n : ℝ) ≤ M n)
    (heat : Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ)) (tp : 0 < θ)
    (dp : 0 < δ) (ep : 0 < ε) :
    ∀ᶠ n in atTop, P.real {z | δ < |sqrt 2 * (sumRead J (m n) (M n) z / sqrt (M n)) -
      sumAmplitude θ * J (sumUnit (m n) (M n)) z|} ≤ ε := by
  let v := fun n => sqrt 2 • sumFull (m n) (M n) - sumAmplitude θ • sumUnit (m n) (M n)
  have H : Tendsto (fun n => ‖v n‖^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using (sum_sensor_error ml mp cap heat tp).pow 2
  filter_upwards [H.eventually (gt_mem_nhds (mul_pos (sq_pos_of_pos dp) ep))] with n small
  have L := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ fun z => sq_nonneg (J (v n) z))
    (Lp.memLp (J (v n))).integrable_sq (δ^2)
  have norm : (∫ z, (J (v n) z)^2 ∂P) = ‖v n‖^2 := by
    rw [← J.norm_map,← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [Real.inner_apply,sq]
  rw [norm] at L
  have bd := (mul_le_mul_iff_right₀ (sq_pos_of_pos dp)).mp (L.trans small.le)
  refine (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)).trans bd
  have ae : ⇑(J (v n)) =ᵐ[P] fun z => sqrt 2 * (sumRead J (m n) (M n) z / sqrt (M n)) -
      sumAmplitude θ * J (sumUnit (m n) (M n)) z := by
    unfold v
    rw [map_sub,map_smul,map_smul]
    filter_upwards [Lp.coeFn_sub (sqrt 2 • J (sumFull (m n) (M n)))
      (sumAmplitude θ • J (sumUnit (m n) (M n))),
      Lp.coeFn_smul (sqrt 2) (J (sumFull (m n) (M n))),
      Lp.coeFn_smul (sumAmplitude θ) (J (sumUnit (m n) (M n))),
      sum_full_read J (m n) (M n)] with z a b c d
    rw [a,Pi.sub_apply,b,c,Pi.smul_apply,Pi.smul_apply,d,smul_eq_mul,smul_eq_mul]
  filter_upwards [ae] with z eq
  intro bad
  rw [← sq_abs (J (v n) z),eq]
  exact pow_le_pow_left₀ dp.le (le_of_lt bad) _

#print axioms permanent_sum_replacement
#print axioms sum_sensor_tail
end KiwiLean.R007.Gaussian

import KiwiLean.R007.CoupledReference
import KiwiLean.P4a.IsonormalShift
import KiwiLean.P4a.WindowGrid
/-! Genuine lower support for the truncated unit field at every fixed level.
A covariance column stays uniformly positive on the compact window. A single
Cameron–Martin direction therefore translates any bounded sample below a
specified level; no Perron asymptotic or conditioning on exterior pins. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
theorem window_interior_column {T t : ℝ} (hT : 0≤T) (ht : t∈Icc 0 T) :
    T*((1/2)*exp (-T)) ≤ ⟪interior T t,interior T 0⟫ := by
  let k : ℝ := (1/2)*exp (-T)
  have f : Continuous (fun x : ℝ => cusp (x-t)*cusp (x-0)) :=
    (cusp_continuous.comp (continuous_id.sub continuous_const)).mul
      (cusp_continuous.comp (continuous_id.sub continuous_const))
  have H := setIntegral_mono_on (integrableOn_const (μ:=volume) (C:=k) (s:=Ioc (0:ℝ) T) (by simp))
    (f.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc (fun x hx => by
      change k ≤ cusp (x-t)*cusp (x-0)
      rw [cusp_product]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply exp_le_exp.mpr
      have hxt : |x-t|≤T := abs_le.mpr ⟨by linarith [hx.1,ht.2],by linarith [hx.2,ht.1]⟩
      rw [sub_zero,abs_of_nonneg hx.1.le]
      linarith [hx.2])
  rw [interior,interior,restricted_inner]
  simpa only [setIntegral_const,Real.volume_real_Ioc_of_le hT,sub_zero,smul_eq_mul,k] using H

theorem cusp_window_support {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) {T : ℝ} (hT : 0<T) (a : ℝ) :
    0 < P.real {w | ∀ q : ℚ, J (interior T (grid T q)) w ≤ a} := by
  let k : ℝ := T*((1/2)*exp (-T))
  have hk : 0<k := by dsimp [k];positivity
  let u := fun q : ℚ => interior T (grid T q)
  let b := interior T 0
  let A : Set (ℚ → ℝ) := {y | ∀ q, y q ≤ a}
  let Y := fun w q => J (u q) w
  let S := fun (n : ℕ) (w : Ω) (q : ℚ) => J (u q) w - (n:ℝ)*⟪u q,b⟫
  have ma : MeasurableSet A := by
    simp only [A,ofPred_forall];exact MeasurableSet.iInter fun q => measurableSet_le (measurable_pi_apply q) measurable_const
  have mY : Measurable Y := Measurable.of_eval fun _ => eval_meas J _
  have mS (n : ℕ) : Measurable (S n) := Measurable.of_eval fun _ => (eval_meas J _).sub_const _
  apply ENNReal.toReal_pos _ (measure_ne_top P _)
  change P (Y ⁻¹' A) ≠ 0
  intro zero
  have zeroY : P.map Y A = 0 := (Measure.map_apply mY ma).trans zero
  have zeroS (n : ℕ) : P ((S n) ⁻¹' A) = 0 := by
    rw [← Measure.map_apply (mS n) ma]
    have ac := shift_ac law u b (-(n:ℝ))
    simpa only [S,sub_eq_add_neg,neg_mul] using ac zeroY
  obtain ⟨_,U,_,cU,_,hU,_⟩ := coupled_continuous_reference law T
  have wu : P Set.univ = 0 := by
    apply measure_mono_null_ae _ (measure_iUnion_null zeroS)
    filter_upwards [ae_all_iff.mpr (fun q : ℚ => hU _ (grid_mem hT.le q))] with w eq
    intro _
    obtain ⟨z,hz⟩ := isCompact_Icc.bddAbove_image (K:=Icc (0:ℝ) T) (cU w).2.continuousOn
    obtain ⟨n,hn⟩ := exists_nat_ge ((z-a)/k)
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    intro q
    change J (interior T (grid T q)) w - (n:ℝ)*⟪u q,b⟫ ≤ a
    rw [eq q]
    have h1 := hz (mem_image_of_mem _ (grid_mem hT.le q))
    have h2 := (div_le_iff₀ hk).mp hn
    have h3 := mul_le_mul_of_nonneg_left (window_interior_column hT.le (grid_mem hT.le q)) (Nat.cast_nonneg (α:=ℝ) n)
    change (n:ℝ)*k ≤ (n:ℝ)*⟪u q,b⟫ at h3
    linarith only [h1,h2,h3]
  simpa only [measure_univ] using wu

theorem cusp_unit_support {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (a : ℝ) :
    0 < P.real {w | ∀ q : ℚ, J (interior 1 (grid 1 q)) w ≤ a} :=
  cusp_window_support law zero_lt_one a

#print axioms window_interior_column
#print axioms cusp_window_support
#print axioms cusp_unit_support
end KiwiLean.R007.Gaussian

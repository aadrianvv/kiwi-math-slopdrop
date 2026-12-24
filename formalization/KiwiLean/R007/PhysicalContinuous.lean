import KiwiLean.R007.PhysicalWhitePair
import KiwiLean.R007.ContinuousReference
/-! A continuous modification of the integral of the two independent physical
white noises on the *same* probability space. Continuity comes from contraction
of the L² increment upon restriction, rather than a blanket smooth-kernel claim. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
theorem interior_increment (s t T : ℝ) :
    ‖interior T s-interior T t‖^2 ≤ |s-t|^2 := by
  have K : ‖interior T s-interior T t‖ ≤ ‖load s-load t‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (interior T s) (interior T t),Lp.coeFn_sub (load s) (load t),
      localLoad_ae (Ioc 0 T) measurableSet_Ioc s,localLoad_ae (Ioc 0 T) measurableSet_Ioc t,
      load_ae s,load_ae t] with y A B L R U V
    rw [A,B]
    change ‖localLoad (Ioc 0 T) measurableSet_Ioc s y-localLoad (Ioc 0 T) measurableSet_Ioc t y‖ ≤ ‖load s y - load t y‖
    rw [L,R,U,V]
    by_cases h : y∈Ioc 0 T <;> simp [h]
  apply (pow_le_pow_left₀ (norm_nonneg _) K 2).trans
  have A : covariance 0=1 := by simp [covariance]
  calc
    _ = 2-2*covariance (t-s) := by
      rw [norm_sub_sq_real,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq]
      simp only [load_inner,sub_self,A]
      ring
    _ ≤ _ := increment_control s t

theorem physical_continuous_reference {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (T : ℝ) :
    ∃ B : ℝ → Ω → ℝ, (∀t,Measurable (B t)) ∧ (∀w, Continuous (fun t => B t w)) ∧
      ∀ t, (fun w => (J (physicalLoad T t) w-J (whiteMirror (physicalLoad T t)) w)/sqrt 2) =ᵐ[P] B t := by
  let : IsProbabilityMeasure P := (law 0).hasGaussianLaw.isProbabilityMeasure
  let v := fun t => diffWeight T t
  let X := fun t => ⇑(J (v t))
  have hg := eval_process law v
  have var (s : ℝ) : Var[X s;P]=⟪v s,v s⟫ := by
    rw [←covariance_self (hg.aemeasurable s)]
    exact eval_cov law _ _
  have K (s t : ℝ) : Var[fun w => X s w-X t w;P] ≤ |s-t|^(2*(1:ℝ)) := by
    rw [variance_fun_sub (Lp.memLp _) (Lp.memLp _),var,var]
    change _-2*cov[⇑(J (v s)),⇑(J (v t));P]+_ ≤ _
    rw [eval_cov law,mul_one,Real.rpow_two]
    simp only [v,diff_gram,physical_log_gram]
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    exact (norm_sub_sq_real (interior T s) (interior T t)).symm.le.trans (interior_increment s t T)
  obtain ⟨B,hB,cB,eB⟩ := KiwiLean.P4b.fbm_continuous (X:=X) (h:=(1:ℝ)) zero_lt_one
    (fun s => eval_meas J _) hg (fun s=>eval_mean law _) K
  exact ⟨B,hB,cB,fun t=>(physical_difference_eval J T t).symm.trans (eB t)⟩
#print axioms interior_increment
#print axioms physical_continuous_reference
end KiwiLean.R007.Gaussian

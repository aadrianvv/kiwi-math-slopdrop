import KiwiLean.R007.PhysicalWhiteLaw
/-! Realize the two original independent physical white-noise channels using
the positive and reflected negative real half-lines. Their normalized
difference has exactly the logarithmic window law. The matching sum channel
is independent of the *whole* difference field. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
def whiteMirror : Driving →ₗᵢ[ℝ] Driving :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ => -x) (Measure.measurePreserving_neg volume)
theorem mirror_orthogonal (s t T : ℝ) :
    ⟪physicalLoad T s, whiteMirror (physicalLoad T t)⟫=0 := by
  let f := fun x : ℝ => -x
  have pres : MeasurePreserving f volume volume := Measure.measurePreserving_neg _
  have E : ⇑(whiteMirror (physicalLoad T t))=ᵐ[volume] (physicalFun T t ∘ f) :=
    (Lp.coeFn_compMeasurePreserving _ pres).trans (pres.quasiMeasurePreserving.ae_eq_comp (physicalLoad_ae T t))
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [physicalLoad_ae T s,E] with x A B
  rw [A,B,Real.inner_apply]
  by_cases z : x∈Ioc 1 (exp T)
  · have nz : f x∉Ioc 1 (exp T) := fun y => by dsimp [f] at y; linarith [y.1,z.1]
    simp [physicalFun,Function.comp_def,z,nz]
  · simp [physicalFun,z]

def sumWeight (T t : ℝ) : Driving := (sqrt 2)⁻¹ • (physicalLoad T t + whiteMirror (physicalLoad T t))
def diffWeight (T t : ℝ) : Driving := (sqrt 2)⁻¹ • (physicalLoad T t - whiteMirror (physicalLoad T t))
private theorem ortho' (s t T : ℝ) : ⟪whiteMirror (physicalLoad T s),physicalLoad T t⟫=0 :=
  (real_inner_comm _ _).trans (mirror_orthogonal t s T)
theorem diff_gram (s t T : ℝ) : ⟪diffWeight T s,diffWeight T t⟫=⟪physicalLoad T s,physicalLoad T t⟫ := by
  simp only [diffWeight,real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,
    mirror_orthogonal,ortho',whiteMirror.inner_map_map]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)]
  have E := congrArg (fun x : ℝ => x*⟪physicalLoad T s,physicalLoad T t⟫) (Real.sq_sqrt (by norm_num : (0:ℝ)≤2))
  nlinarith only [E]
theorem sum_diff_orthogonal (s t T : ℝ) : ⟪sumWeight T s,diffWeight T t⟫=0 := by
  simp only [sumWeight,diffWeight,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_sub_right,
    mirror_orthogonal,ortho',whiteMirror.inner_map_map,sub_zero,zero_sub,add_neg_cancel,mul_zero]
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} {J' : Driving →ₗᵢ[ℝ] (Lp ℝ 2 Q)}
theorem actual_noise_pair (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (T : ℝ) :
    IndepFun (fun w t => J (physicalLoad T t) w) (fun w t => J (whiteMirror (physicalLoad T t)) w) P ∧
    IndepFun (fun w t => J (sumWeight T t) w) (fun w t => J (diffWeight T t) w) P :=
  ⟨eval_indep law _ _ (fun s t => mirror_orthogonal s t T),
   eval_indep law _ _ (fun s t => sum_diff_orthogonal s t T)⟩
theorem physical_difference_eval (J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (T s : ℝ) : ⇑(J (diffWeight T s)) =ᵐ[P] fun w =>
    (J (physicalLoad T s) w-J (whiteMirror (physicalLoad T s)) w)/sqrt 2 := by
  let A := J (physicalLoad T s)
  let B := J (whiteMirror (physicalLoad T s))
  rw [diffWeight,map_smul,map_sub]
  filter_upwards [Lp.coeFn_smul ((sqrt 2)⁻¹) (A-B),Lp.coeFn_sub A B] with w h₁ h₂
  change ((sqrt 2)⁻¹ • (A-B)) w=_
  rw [h₁];change (sqrt 2)⁻¹*(A-B) w=_
  rw [h₂];ring
theorem physical_difference_law [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u, HasLaw ⇑(J' u) (gaussianReal 0 (‖u‖₊^2)) Q)
    {ι : Type} [Countable ι] (T : ℝ) (t b : ι → ℝ) :
    P {w | ∀ i, (J (physicalLoad T (t i)) w - J (whiteMirror (physicalLoad T (t i))) w)/sqrt 2 ≤ b i} =
      Q {w | ∀ i, J' (interior T (t i)) w ≤ b i} := by
  refine (measure_congr (t:={w | ∀ i, J (diffWeight T (t i)) w ≤ b i}) ?_).trans ?_
  · filter_upwards [ae_all_iff.mpr (fun i => physical_difference_eval J T (t i))] with w all
    apply propext; exact forall_congr' (fun i => by rw [all i])
  apply KiwiLean.P4a.countable_barrier_eq (eval_process law (fun i=>diffWeight T (t i)))
    (eval_process law' (fun i=>interior T (t i))) (fun _=>eval_meas J _) (fun _=>eval_meas J' _)
    (fun _=>eval_mean law _) (fun _=>eval_mean law' _)
  intro x y
  rw [eval_cov law,eval_cov law',diff_gram,physical_log_gram]

#print axioms actual_noise_pair
#print axioms physical_difference_law
end KiwiLean.R007.Gaussian

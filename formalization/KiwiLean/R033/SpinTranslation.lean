import KiwiLean.R033.SpinProducts
import KiwiLean.R033.GaussianColumnDerivative

/-! Translate signs by the covariance column in two ways. This yields
a Gaussian integration-by-parts identity for a product of spins. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

variable {ι : Type*} [LinearOrder ι]
def spinShift (G : PathLaw stationary) (I : Finset ι) (t c : ι → ℝ) (h : ℝ) : ℝ :=
  ∫ w, spinProd I (fun i => G.X (t i) w + h*c i) ∂G.μ

omit [LinearOrder ι] in
theorem spinShift_column (G : PathLaw stationary) (I : Finset ι) (t : ι → ℝ) (s : ℝ) :
    HasDerivAt (spinShift G I t (fun i => stationary (t i) s))
      (∫ w, G.X s w * spinProd I (fun i => G.X (t i) w) ∂G.μ) 0 := by
  let f := fun y : C(ℝ,ℝ) => spinProd I (fun i => y (t i))
  have mf : Measurable f := measurable_spinProd I (fun i => ContinuousMap.measurable_eval _)
  let H := fun z => f (sechLift G s z)
  have mH : Measurable H := mf.comp (sechLift_preserving G s).measurable
  have der := gaussian_column_derivative (P := G.μ) mH (fun z => (abs_spinProd I _).le)
  have e : spinShift G I t (fun i => stationary (t i) s) =
      fun h => ∫ z, H (z.1,z.2+h) ∂G.μ.prod (gaussianReal 0 1) := by
    funext h
    let a := fun y : C(ℝ,ℝ) => spinProd I (fun i => y (t i) + h*stationary (t i) s)
    have ma : Measurable a := measurable_spinProd I (fun i => (ContinuousMap.measurable_eval _).add_const _)
    refine (sechLift_integral G s ma).trans ?_
    refine integral_congr_ae (ae_of_all _ fun z => spinProd_congr fun i _ => ?_)
    dsimp only [sechLift_apply]
    ring
  have m : Measurable (fun y : C(ℝ,ℝ) => y s * f y) := (ContinuousMap.measurable_eval _).mul mf
  rw [e]
  change HasDerivAt _ (∫ w, G.path w s * f (G.path w) ∂G.μ) _
  rw [sechLift_integral G s m]
  simp_rw [sechLift_self]
  exact der

theorem spinShift_step (G : PathLaw stationary) (I : Finset ι) {t : ι → ℝ}
    (ht : StrictMono t) {j : ι} (jm : j ∈ I) {c d : ι → ℝ}
    (dj : d j = 0) (eq : ∀ i, i ≠ j → c i = d i) :
    HasDerivAt (fun h => spinShift G I t c h - spinShift G I t d h)
      (2 * gaussianPDFReal 0 1 0 * (c j * (spinParity I j * spinMoment G (I.erase j) t))) 0 := by
  let L := sechLift G (t j)
  let H := fun h (z : G.Ω × ℝ) =>
    spinProd (I.erase j) (fun i => L z (t i) + h*c i)
  let A := fun w => spinParity I j * spinProd (I.erase j) (fun i => G.X (t i) w)
  have mL := (sechLift_preserving G (t j)).measurable
  have mH : ∀ h, Measurable (H h) := by
    intro h
    apply measurable_spinProd
    intro i
    unfold L
    exact ((ContinuousMap.measurable_eval _).comp mL).add_const _
  have tH : ∀ᵐ w ∂G.μ, ∀ x : ℝ → ℝ, Tendsto x (𝓝[≠] 0) (𝓝 0) →
      Tendsto (fun h => H h (w,x h)) (𝓝[≠] 0) (𝓝 (A w)) := by
    filter_upwards [sech_nonzero_finset G I t] with w hw
    intro x tx
    have e : spinProd (I.erase j) (fun i => arg (t i - t j)*G.X (t i) w) = A w :=
      spinProd_arg ht _ hw
    rw [←e]
    refine spinProd_tendsto _ (fun i hi => ?_) (fun i _ => ?_)
    · obtain ⟨nij,im⟩ := Finset.mem_erase.mp hi
      exact mul_ne_zero (sech_arg_ne (ht.injective.ne nij)) (hw i im)
    · have h0 : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [H,L,sechLift_apply,mul_zero,zero_mul,add_zero] using
        (((tx.const_mul (stationary (t i) (t j))).const_add
          (arg (t i - t j)*G.X (t i) w)).add (h0.mul_const (c i)))
  have l := spin_crossing (B := fun _ _ => c j) (d := fun _ => |c j|)
    (fun _ => measurable_const) mH (fun _ _ => (abs_spinProd _ _).le) (integrable_const _)
    (Eventually.of_forall fun _ _ => le_rfl) (fun _ => tendsto_const_nhds) tH
  have e (h : ℝ) : spinShift G I t c h - spinShift G I t d h =
      ∫ z, (spin (z.2 + h*c j) - spin z.2) * H h z ∂G.μ.prod (gaussianReal 0 1) := by
    let a := fun e : ι → ℝ => fun y : C(ℝ,ℝ) =>
      spinProd I (fun i => y (t i) + h*e i)
    have ma (e) : Measurable (a e) := measurable_spinProd I (fun i => (ContinuousMap.measurable_eval _).add_const _)
    have ia (e) : Integrable (fun w => a e (G.path w)) G.μ :=
      integrable_spinProd I (fun i => (G.meas _).add_const _)
    change (∫ w, a c (G.path w) ∂G.μ) - (∫ w, a d (G.path w) ∂G.μ) = _
    rw [←integral_sub (ia c) (ia d)]
    refine (sechLift_integral G (t j) ((ma c).sub (ma d))).trans ?_
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change a c (L z) - a d (L z) = _
    have step (e : ι → ℝ) (he : ∀ i, i ≠ j → c i = e i) :
        a e (L z) = spin (z.2 + h*e j) * H h z := by
      unfold a spinProd
      rw [←Finset.mul_prod_erase _ _ jm]
      dsimp only
      rw [show L z (t j) = z.2 from sechLift_self _ _ _]
      exact congrArg (_ * ·) (spinProd_congr fun i hi => by rw [he i (Finset.mem_erase.mp hi).1])
    rw [step c (fun _ _ => rfl),step d eq,dj,mul_zero,add_zero,←sub_mul]
  have z : spinShift G I t c 0 - spinShift G I t d 0 = 0 := by simp [spinShift]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,z,sub_zero,smul_eq_mul,e]
  unfold A at l
  simp_rw [integral_const_mul] at l
  exact l

theorem spinShift_derivative (G : PathLaw stationary) (I : Finset ι) {t : ι → ℝ}
    (ht : StrictMono t) (c : ι → ℝ) :
    HasDerivAt (spinShift G I t c)
      (∑ j ∈ I, 2 * gaussianPDFReal 0 1 0 *
        (c j * (spinParity I j * spinMoment G (I.erase j) t))) 0 := by
  let f := fun j => 2 * gaussianPDFReal 0 1 0 *
    (c j * (spinParity I j * spinMoment G (I.erase j) t))
  let C := fun (J : Finset ι) i => if i ∈ J then c i else 0
  have der (J : Finset ι) (sub : J ⊆ I) :
      HasDerivAt (spinShift G I t (C J)) (∑ j ∈ J, f j) 0 := by
    induction J using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have e : spinShift G I t (C ∅) = fun _ => spinMoment G I t := by
        funext h
        simp [spinShift,C,spinMoment]
      rw [e]
      exact hasDerivAt_const _ _
    | @insert j J jm ih =>
      have dj : C J j = 0 := by simp [C,jm]
      have eq : ∀ i, i ≠ j → C (insert j J) i = C J i :=
        fun i ni => by simp [C,ni]
      have step := spinShift_step G I ht (sub (Finset.mem_insert_self _ _)) dj eq
      have e : C (insert j J) j = c j := by simp [C]
      rw [e] at step
      have a := step.add (ih ((Finset.subset_insert j J).trans sub))
      rw [Finset.sum_insert jm]
      simpa only [Pi.add_def,sub_add_cancel,f] using a
  have e : spinShift G I t (C I) = spinShift G I t c := by
    funext h
    refine integral_congr_ae (ae_of_all _ fun w => spinProd_congr fun i hi => ?_)
    simp [C,hi]
  rw [←e]
  exact der I (Finset.Subset.refl _)

theorem spin_column_identity (G : PathLaw stationary) (I : Finset ι) {t : ι → ℝ}
    (ht : StrictMono t) (s : ℝ) :
    (∫ w, G.X s w * spinProd I (fun i => G.X (t i) w) ∂G.μ) =
      ∑ j ∈ I, 2 * gaussianPDFReal 0 1 0 *
        (stationary (t j) s * (spinParity I j * spinMoment G (I.erase j) t)) :=
  (spinShift_column G I t s).unique (spinShift_derivative G I ht _)

#print axioms spin_column_identity
end KiwiLean.R033

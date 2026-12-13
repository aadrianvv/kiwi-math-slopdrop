import KiwiLean.P4b.MassTransport
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod

/-! Two estimates stable under tensorisation. The second is the elementary
Gaussian likelihood-ratio bound, with no nonsingularity requirement. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory ProbabilityTheory Real
noncomputable section

structure Test {E : Type*} [TopologicalSpace E] (f : E → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ x, 0 < f x
  le : ∀ x, f x ≤ 1

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology E] [SecondCountableTopology F]
    {f : E → ℝ} {μ : Measure E} {ν : Measure F}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology E] [SecondCountableTopology F] in
lemma Test.comp (hf : Test f) {g : F → E} (hg : Continuous g) :
    Test (f ∘ g) := ⟨hf.cont.comp hg,fun _ ↦ hf.pos _,fun _ ↦ hf.le _⟩

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma Test.sq (hf : Test f) : Test (fun x ↦ f x ^ 2) := by
  refine ⟨hf.cont.pow 2,fun x ↦ pow_pos (hf.pos x) _,fun x ↦ ?_⟩
  exact pow_le_one₀ (hf.pos x).le (hf.le x)

omit [SecondCountableTopology E] in
lemma Test.int [IsProbabilityMeasure μ] (hf : Test f) : Integrable f μ := by
  apply Integrable.mono' (integrable_const (1:ℝ)) hf.cont.aestronglyMeasurable
  exact Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs,abs_of_pos (hf.pos x)]
    exact hf.le x

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [SecondCountableTopology F] in
lemma Test.avg [IsProbabilityMeasure ν] {g : E × F → ℝ} (hg : Test g) :
    Test (fun x ↦ ∫ y, g (x,y) ∂ν) := by
  have ht (x : E) : Test (fun y : F ↦ g (x,y)) :=
    hg.comp (continuous_const.prodMk continuous_id)
  constructor
  · apply continuous_of_dominated (bound := fun _ ↦ (1:ℝ))
    · exact fun x ↦ (ht x).cont.aestronglyMeasurable
    · exact fun x ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs,abs_of_pos (hg.pos (x,y))]
        exact hg.le _
    · exact integrable_const _
    · exact Eventually.of_forall fun y ↦ hg.cont.comp (continuous_id.prodMk continuous_const)
  · intro x
    rw [integral_pos_iff_support_of_nonneg (fun y ↦ (hg.pos (x,y)).le) (ht x).int]
    have hs : Function.support (fun y ↦ g (x,y)) = Set.univ :=
      Set.eq_univ_of_forall (fun y ↦ (hg.pos (x,y)).ne')
    rw [hs,measure_univ]
    exact zero_lt_one
  · intro x
    simpa using integral_mono ((ht x).int (μ := ν)) (integrable_const (1:ℝ))
      (show (fun y ↦ g (x,y)) ≤ fun _ ↦ (1:ℝ) from fun y ↦ hg.le (x,y))

/-- Prékopa–Leindler restricted to bounded positive tests. -/
def PL [NormedSpace ℝ E] (μ : Measure E) : Prop :=
  ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → u+v = 1 →
    ∀ {f g h : E → ℝ}, Test f → Test g → Test h →
      (∀ x y, f x ^ u * g y ^ v ≤ h (u • x + v • y)) →
      (∫ x, f x ∂μ) ^ u * (∫ y, g y ∂μ) ^ v ≤ ∫ z, h z ∂μ

def Shift (μ : Measure E) (w : E) (Q : ℝ) : Prop :=
  ∀ {f : E → ℝ}, Test f → (∫ x, f x ∂μ)^2 ≤ exp Q * ∫ x, f (x+w)^2 ∂μ

private lemma pdf_cont (a : ℝ) : Continuous (gaussianPDFReal a 1) := by
  unfold gaussianPDFReal
  fun_prop

private lemma pdf_int (a : ℝ) {f : ℝ → ℝ} (hf : Test f) :
    Integrable (fun x ↦ gaussianPDFReal a 1 x * f x) := by
  refine Integrable.mono' (integrable_gaussianPDFReal a 1)
    ((pdf_cont a).mul hf.cont).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hp := gaussianPDFReal_pos a 1 x one_ne_zero
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos hp (hf.pos x))]
  exact mul_le_of_le_one_right hp.le (hf.le x)

private lemma pdf_pl {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1) (x y : ℝ) :
    gaussianPDFReal 0 1 x ^ u * gaussianPDFReal 0 1 y ^ v ≤
      gaussianPDFReal 0 1 (u*x + v*y) := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  have hc : 0 < (√(2 * π))⁻¹ := by positivity
  rw [Real.mul_rpow hc.le (exp_pos _).le,Real.mul_rpow hc.le (exp_pos _).le,
    mul_mul_mul_comm,← Real.rpow_add hc,hs,Real.rpow_one,← exp_mul,← exp_mul,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply exp_le_exp.mpr
  have h : (u*x+v*y)^2 ≤ u*x^2+v*y^2 := by
    calc
      _ ≤ (u*x+v*y)^2 + u*v*(x-y)^2 := le_add_of_nonneg_right (by positivity)
      _ = (u+v)*(u*x^2+v*y^2) := by ring
      _ = _ := by rw [hs,one_mul]
  linarith

theorem standard_pl : PL (gaussianReal 0 1) := by
  intro u v hu hv hs f g h hf hg hh hfg
  simp only [integral_gaussianReal_eq_integral_smul one_ne_zero,smul_eq_mul]
  refine prekopa_real hu hv hs ((pdf_cont 0).mul hf.cont) ((pdf_cont 0).mul hg.cont)
    ((pdf_cont 0).mul hh.cont) (fun x ↦ mul_pos (gaussianPDFReal_pos _ _ x one_ne_zero) (hf.pos x))
    (fun x ↦ mul_pos (gaussianPDFReal_pos _ _ x one_ne_zero) (hg.pos x))
    (pdf_int 0 hf) (pdf_int 0 hg) (pdf_int 0 hh) ?_
  intro x y
  have hx := hf.pos x
  have hy := hg.pos y
  rw [Real.mul_rpow (gaussianPDFReal_nonneg ..) hx.le,
    Real.mul_rpow (gaussianPDFReal_nonneg ..) hy.le,mul_mul_mul_comm]
  exact mul_le_mul (pdf_pl hu hv hs x y) (hfg x y) (by positivity)
    (gaussianPDFReal_nonneg ..)

private lemma density_square (x s : ℝ) :
    gaussianPDFReal 0 1 x ^ 2 =
      exp (s^2) * gaussianPDFReal s 1 x * gaussianPDFReal (-s) 1 x := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  rw [mul_pow,sq (exp _),← exp_add]
  calc
    _ = (√(2 * π))⁻¹ ^ 2 * exp (s^2 + (-(x-s)^2/2) + (-(x- -s)^2/2)) := by
      congr 2
      ring
    _ = _ := by rw [exp_add,exp_add]; ring

theorem standard_shift (s : ℝ) : Shift (gaussianReal 0 1) s (s^2) := by
  intro f hf
  let p := ∫ x, gaussianPDFReal 0 1 x * f x
  have h (x) : 2*p*(gaussianPDFReal 0 1 x * f x) ≤
      exp (s^2) * (gaussianPDFReal s 1 x * (f x)^2) + p^2 * gaussianPDFReal (-s) 1 x := by
    apply le_of_mul_le_mul_right _ (gaussianPDFReal_pos (-s) 1 x one_ne_zero)
    have hs := congrArg (fun t : ℝ ↦ t * (f x)^2) (density_square x s)
    nlinarith only [hs,sq_nonneg (p * gaussianPDFReal (-s) 1 x - gaussianPDFReal 0 1 x * f x)]
  have he := integral_mono ((pdf_int 0 hf).const_mul (2*p))
    (((pdf_int s hf.sq).const_mul (exp (s^2))).add
      ((integrable_gaussianPDFReal (-s) 1).const_mul (p^2))) (fun x ↦ h x)
  simp only [Pi.add_apply] at he
  rw [integral_add ((pdf_int s hf.sq).const_mul (exp (s^2)))
    ((integrable_gaussianPDFReal (-s) 1).const_mul (p^2)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_gaussianPDFReal_eq_one _ one_ne_zero] at he
  have hadd : (gaussianReal 0 1).map (fun x ↦ x + s) = gaussianReal s 1 := by
    simpa using (gaussianReal_map_add_const (μ := 0) (v := 1) s)
  have htrans : (∫ x, f (x+s)^2 ∂gaussianReal 0 1) = ∫ y, f y ^ 2 ∂gaussianReal s 1 := by
    rw [← hadd,integral_map (by fun_prop) hf.sq.cont.aestronglyMeasurable]
  rw [htrans]
  simp only [integral_gaussianReal_eq_integral_smul one_ne_zero,smul_eq_mul]
  dsimp only [p] at he
  linarith only [he]

#print axioms standard_pl
#print axioms standard_shift
end
end KiwiLean.P4b.Gauss

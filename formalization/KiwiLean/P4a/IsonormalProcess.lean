import KiwiLean.P4a.Isonormal
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! Any Hilbert Gram kernel is the covariance of a centered Gaussian
process. On a given isonormal space all choices of vectors are joint. -/
namespace KiwiLean.P4a.Isonormal
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

variable {ι T Ω E : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →ₗᵢ[ℝ] (Lp ℝ 2 P)}

theorem eval_meas (J : E →ₗᵢ[ℝ] (Lp ℝ 2 P)) (x : E) : Measurable ⇑(J x) :=
  (Lp.stronglyMeasurable (J x)).measurable

theorem eval_inner (J : E →ₗᵢ[ℝ] (Lp ℝ 2 P)) (x y : E) :
    (∫ ω, J x ω * J y ω ∂P) = ⟪x,y⟫ := by
  rw [← J.inner_map_map x y,L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω ↦ mul_comm _ _

theorem eval_mean (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (x : E) : (∫ ω, J x ω ∂P) = 0 := by
  rw [(hJ x).integral_eq,integral_id_gaussianReal]

theorem linear_eval [Fintype ι] (J : E →ₗᵢ[ℝ] (Lp ℝ 2 P)) (u : ι → E)
    (L : (ι → ℝ) →L[ℝ] ℝ) :
    ∃ x, ⇑(J x) =ᵐ[P] fun ω ↦ L (fun i ↦ J (u i) ω) := by
  classical
  let b (i : ι) : ι → ℝ := Pi.single i (1:ℝ)
  have he (f : ι → ℝ) : f = ∑ i, f i • b i := by
    ext j
    simp [Finset.sum_apply,b,Pi.single_apply]
  refine ⟨∑ i, L (b i) • u i,?_⟩
  rw [map_sum]
  simp_rw [map_smul]
  refine (Lp.coeFn_finsetSum _ _).trans
    ((eventuallyEq_sum fun i _ ↦ Lp.coeFn_smul (L (b i)) (J (u i))).trans ?_)
  refine Eventually.of_forall fun ω ↦ ?_
  conv => rhs; dsimp only; rw [he (fun i ↦ J (u i) ω),map_sum]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

theorem eval_gaussian [Fintype ι] (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (u : ι → E) : HasGaussianLaw (fun ω i ↦ J (u i) ω) P := by
  have hm : Measurable (fun ω i ↦ J (u i) ω) := Measurable.of_eval fun i ↦ eval_meas J (u i)
  refine ⟨hm.aemeasurable,isGaussian_of_isGaussian_map fun L ↦ ?_⟩
  obtain ⟨x,hx⟩ := linear_eval J u L
  rw [Measure.map_map L.measurable hm,Function.comp_def,← Measure.map_congr hx]
  exact (hJ x).hasGaussianLaw.isGaussian_map

theorem eval_process (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (u : T → E) : IsGaussianProcess (fun t ω ↦ J (u t) ω) P :=
  ⟨fun I ↦ eval_gaussian hJ (fun i : I ↦ u i)⟩

theorem exists_gaussian_family [CompleteSpace E] (u : T → E) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ X : T → Ω → ℝ, (∀ t, Measurable (X t)) ∧ IsGaussianProcess X P ∧
        (∀ t, (∫ ω, X t ω ∂P) = 0) ∧
        ∀ s t, (∫ ω, X s ω * X t ω ∂P) = ⟪u s, u t⟫ := by
  obtain ⟨Ω,m,P,hP,J,hJ⟩ := exists_family E
  exact ⟨Ω,m,P,hP,fun t ω ↦ J (u t) ω,fun t ↦ eval_meas J _,eval_process hJ u,
    fun t ↦ eval_mean hJ _,fun s t ↦ eval_inner J _ _⟩

#print axioms eval_process
#print axioms exists_gaussian_family
end
end KiwiLean.P4a.Isonormal

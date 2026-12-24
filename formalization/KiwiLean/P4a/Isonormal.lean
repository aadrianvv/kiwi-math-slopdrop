import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! A real isonormal process on any Hilbert space, by the Gaussian
coordinate isometry. No separability assumption on the index set. -/
namespace KiwiLean.P4a.Isonormal
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology
noncomputable section

variable {ι : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def noise (ι : Type) : Measure (ι → ℝ) :=
  Measure.infinitePi (fun _ : ι ↦ gaussianReal 0 1)

instance : IsProbabilityMeasure (noise ι) := by unfold noise; infer_instance

theorem coord_law (i : ι) : HasLaw (fun ω : ι → ℝ ↦ ω i) (gaussianReal 0 1) (noise ι) :=
  ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ _⟩

theorem coord_indep : iIndepFun (fun (i : ι) (ω : ι → ℝ) ↦ ω i) (noise ι) :=
  iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)

def axis (i : ι) : Lp ℝ 2 (noise ι) := (coord_law i).hasGaussianLaw.memLp_two.toLp _

theorem axis_ae (i : ι) : ⇑(axis i) =ᵐ[noise ι] fun ω ↦ ω i :=
  MemLp.coeFn_toLp _

theorem axis_orthonormal : Orthonormal ℝ (axis (ι := ι)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  have hi := (coord_law i).hasGaussianLaw.memLp_two
  have hj := (coord_law j).hasGaussianLaw.memLp_two
  have hc : ⟪axis i, axis j⟫ = cov[fun ω ↦ ω i,fun ω ↦ ω j; noise ι] := by
    rw [L2.inner_def,covariance_eq_sub hi hj,(coord_law i).integral_eq,
      integral_id_gaussianReal,zero_mul,sub_zero]
    apply integral_congr_ae
    filter_upwards [axis_ae i,axis_ae j] with ω hi' hj'
    rw [hi',hj',Real.inner_apply,Pi.mul_apply,mul_comm]
  rw [hc]
  split_ifs with he
  · subst j
    rw [covariance_self (coord_law i).aemeasurable,(coord_law i).variance_eq,
      variance_id_gaussianReal,NNReal.coe_one]
  exact (coord_indep.indepFun he).covariance_eq_zero hi hj

theorem finite_char (s : Finset ι) (c : ι → ℝ) (t : ℝ) :
    charFun ((noise ι).map ⇑(∑ i ∈ s, c i • axis i)) t =
      Complex.exp (-((∑ i ∈ s, c i ^ 2 : ℝ) : ℂ) * t^2 / 2) := by
  let X (i : ι) (ω : ι → ℝ) := c i * ω i
  have ha : ⇑(∑ i ∈ s, c i • axis i) =ᵐ[noise ι] ∑ i ∈ s, X i := by
    refine (Lp.coeFn_finsetSum s _).trans (eventuallyEq_sum fun i _ ↦ ?_)
    filter_upwards [Lp.coeFn_smul (c i) (axis i),axis_ae i] with ω h h'
    rw [h,Pi.smul_apply,h']
    rfl
  have hi : iIndepFun X (noise ι) := coord_indep.comp (fun i x ↦ c i * x)
    (fun _ ↦ measurable_const.mul measurable_id)
  have hl (i : ι) := gaussianReal_const_mul (coord_law i) (c i)
  rw [Measure.map_congr ha,(hi.restrict s).charFun_map_finsetSum_eq_prod
    (fun i _ ↦ (hl i).aemeasurable),Finset.prod_apply]
  have hx (i : ι) : charFun ((noise ι).map (X i)) t =
      Complex.exp (-((c i ^ 2 : ℝ) : ℂ) * t ^ 2 / 2) := by
    rw [show (noise ι).map (X i) = _ from (hl i).map_eq,charFun_gaussianReal]
    simp [neg_mul,neg_div]
  change (∏ i ∈ s, charFun ((noise ι).map (X i)) t) = _
  simp_rw [hx]
  rw [← Complex.exp_sum,Complex.ofReal_sum,← Finset.sum_div,← Finset.sum_mul,Finset.sum_neg_distrib]

private theorem closed_char {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (t : ℝ) :
    IsClosed {z : Lp ℝ 2 P × ℝ | charFun (P.map ⇑z.1) t =
      Complex.exp (-(z.2:ℂ)*t^2/2)} := by
  refine IsSeqClosed.isClosed fun u z hu hz ↦ ?_
  have hd := (tendstoInMeasure_of_tendsto_Lp hz.fst_nhds).tendstoInDistribution
    (fun i ↦ (Lp.aestronglyMeasurable (u i).1).aemeasurable)
  have hf : Continuous (fun w : Lp ℝ 2 P × ℝ ↦ Complex.exp (-(w.2:ℂ)*t^2/2)) := by fun_prop
  exact tendsto_nhds_unique (hd.tendsto_charFun t)
    ((hf.tendsto z).comp hz |>.congr (fun n ↦ (hu n).symm))

theorem basis_family (b : HilbertBasis ι ℝ E) :
    ∃ J : E →ₗᵢ[ℝ] (Lp ℝ 2 (noise ι)),
      ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) (noise ι) := by
  let J := axis_orthonormal.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry
  refine ⟨J,fun x ↦ ⟨(Lp.aestronglyMeasurable (J x)).aemeasurable,Measure.ext_of_charFun ?_⟩⟩
  funext t
  let c : ι → ℝ := b.repr x
  have hx : HasSum (fun i ↦ c i • axis i) (J x) :=
    axis_orthonormal.orthogonalFamily.hasSum_linearIsometry (b.repr x)
  have hs : HasSum (fun i ↦ c i ^ 2) (‖x‖^2) := by
    simpa only [real_inner_self_eq_norm_sq,real_inner_comm x,pow_two,c,
      HilbertBasis.repr_apply_apply] using b.hasSum_inner_mul_inner x x
  have hh := (closed_char (noise ι) t).mem_of_tendsto (hx.prodMk_nhds hs)
    (Eventually.of_forall fun s ↦ finite_char s c t)
  change charFun ((noise ι).map ⇑(J x)) t = Complex.exp (-((‖x‖^2:ℝ):ℂ)*t^2/2) at hh
  rw [hh,charFun_gaussianReal]
  simp [neg_mul,neg_div]

theorem exists_family (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ J : E →ₗᵢ[ℝ] (Lp ℝ 2 P), ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P := by
  obtain ⟨s,b,_⟩ := exists_hilbertBasis ℝ E
  exact ⟨s → ℝ,inferInstance,noise s,inferInstance,basis_family b⟩

#print axioms exists_family
end
end KiwiLean.P4a.Isonormal

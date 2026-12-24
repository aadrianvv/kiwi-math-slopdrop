import KiwiLean.P5d.HaarGaussian

/-! A rank-one regression adapted to the direction of the shear.
Invert the covariance form on the dual at evaluation at the all-ones
vector. The resulting scalar projection is independent of the residual.
No diagonal rescaling of the original walk is needed. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Module
open scoped NNReal
noncomputable section

variable {d : ℕ} {μ : Measure (VectorD d)}

def FullLaw (μ : Measure (VectorD d)) : Prop :=
  ∀ L : VectorD d →L[ℝ] ℝ, L ≠ 0 → 0 < variance L μ

def residual (U : VectorD d →L[ℝ] ℝ) : VectorD d →L[ℝ] VectorD d :=
  ContinuousLinearMap.id ℝ _ - U.smulRight (1 : VectorD d)

theorem residual_apply (U : VectorD d →L[ℝ] ℝ) (x : VectorD d) :
    residual U x = x - U x • (1 : VectorD d) := rfl

structure GaussianLine (μ : Measure (VectorD d)) (U : VectorD d →L[ℝ] ℝ) : Prop where
  unit : U 1 = 1
  indep : IndepFun U (residual U) μ

private theorem dual_dim (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : finrank ℝ V = finrank ℝ (V →L[ℝ] ℝ) := by
  calc
    _ = finrank ℝ (Module.Dual ℝ V) := by simp
    _ = _ := (LinearMap.toContinuousLinearMap :
      (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).finrank_eq

theorem CenteredLaw.line (h : CenteredLaw μ) (hf : FullLaw μ) (hd : 0 < d) :
    ∃ U, GaussianLine μ U := by
  let _ : IsGaussian μ := h.gaussian
  have hm : MemLp id 2 μ := IsGaussian.hasGaussianLaw_id.memLp_two
  let C := covarianceBilinDual μ
  have hp (L : StrongDual ℝ (VectorD d)) (hL : L ≠ 0) : 0 < C L L := by
    dsimp only [C]
    rw [covarianceBilinDual_self_eq_variance hm]
    exact hf L hL
  have hi : Function.Injective C.toLinearMap := by
    intro L M he
    change C L = C M at he
    by_contra hn
    have hz := hp (L-M) (sub_ne_zero.mpr hn)
    rw [map_sub C L M,he,sub_self] at hz
    exact (lt_irrefl (0:ℝ)) hz
  have hs : Function.Surjective C.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (dual_dim (StrongDual ℝ (VectorD d)))).mp hi
  let ev : StrongDual ℝ (VectorD d) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (1 : VectorD d)
  obtain ⟨L,hL⟩ := hs ev
  change C L = ev at hL
  have hn : L ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hL
    have ha := DFunLike.congr_fun hL (ContinuousLinearMap.proj (⟨0,hd⟩ : Fin d))
    exact zero_ne_one (show (0:ℝ) = 1 from ha)
  have hv : 0 < L 1 := by
    have hh := hp L hn
    rw [hL] at hh
    exact hh
  let U := (L 1)⁻¹ • L
  have hu : U 1 = 1 := inv_mul_cancel₀ hv.ne'
  have hr : residual U 1 = 0 := by rw [residual_apply,hu,one_smul,sub_self]
  refine ⟨U,hu,?_⟩
  have hj : HasGaussianLaw (fun x ↦ (U x,residual U x)) μ :=
    IsGaussian.hasGaussianLaw_id.map_fun (U.prod (residual U))
  refine hj.indepFun_of_covariance_strongDual (fun A F ↦ ?_)
  have ha : A.comp U = (A 1) • U := by
    ext x
    change A (U x) = A 1 * U x
    rw [mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
  change covariance (A.comp U) (F.comp (residual U)) μ = 0
  rw [← covarianceBilinDual_eq_covariance hm,ha]
  change C ((A 1) • ((L 1)⁻¹ • L)) (F.comp (residual U)) = 0
  rw [map_smul,map_smul,hL]
  change A 1 * ((L 1)⁻¹ * F (residual U 1)) = 0
  rw [hr,map_zero,mul_zero,mul_zero]

theorem CenteredLaw.projection (h : CenteredLaw μ) (L : VectorD d →L[ℝ] ℝ) :
    μ.map L = gaussianReal 0 (variance L μ).toNNReal := by
  obtain ⟨v,hv⟩ := h L
  rw [← variance_id_map L.continuous.measurable.aemeasurable,hv,variance_id_gaussianReal,
    Real.toNNReal_coe]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

def FullCovariance (X : Ω → ℕ → VectorD d) (P : Measure Ω) : Prop :=
  ∀ L : VectorD d →L[ℝ] ℝ, L ≠ 0 → 0 < variance (fun ω ↦ L (X ω 0)) P

theorem BrownianMesh.unit_full (hB : BrownianMesh X P B) (hf : FullCovariance X P) :
    FullLaw (unitLaw B) := by
  intro L hn
  rw [← variance_id_map L.continuous.measurable.aemeasurable,hB.unit_projection L,
    variance_id_gaussianReal,Real.coe_toNNReal _ (hf L hn).le]
  exact hf L hn

#print axioms CenteredLaw.line
#print axioms BrownianMesh.unit_full
end
end KiwiLean.P5d

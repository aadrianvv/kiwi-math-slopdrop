import KiwiLean.P5e.StandardEndpoint
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! No matrix square root is needed. Normalize a chosen linear
functional and use a nonzero vector in its covariance kernel as the
second functional. The pair has the standard planar product law. -/
namespace KiwiLean.P5e.Squash
open MeasureTheory ProbabilityTheory KiwiLean.P5d Module Real
noncomputable section

variable {d : ℕ} {ν : Measure (VectorD d)}

def Standardizable (ν : Measure (VectorD d)) : Prop :=
  ∀ L : StrongDual ℝ (VectorD d), ν.map L = gaussianReal 0 (ProbabilityTheory.variance L ν).toNNReal

def Nonsingular (ν : Measure (VectorD d)) : Prop :=
  ∀ L : StrongDual ℝ (VectorD d), L ≠ 0 → 0 < ProbabilityTheory.variance L ν

theorem standardize (h : Standardizable ν) (hn : Nonsingular ν)
    {L : StrongDual ℝ (VectorD d)} (hL : L ≠ 0) :
    ∃ c > (0:ℝ), ν.map (c • L) = normal 1 := by
  have hp := hn L hL
  let c := (√(ProbabilityTheory.variance L ν))⁻¹
  have he : ProbabilityTheory.variance (⇑(c • L)) ν = 1 := by
    change ProbabilityTheory.variance (fun x ↦ c * L x) ν = 1
    rw [variance_const_mul]
    unfold c
    rw [inv_pow,sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  refine ⟨c,by unfold c; positivity,?_⟩
  rw [h,he]
  rfl

theorem dual_rank (d : ℕ) : finrank ℝ (StrongDual ℝ (VectorD d)) = d := by
  have he := (LinearMap.toContinuousLinearMap :
    (VectorD d →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (VectorD d →L[ℝ] ℝ)).finrank_eq
  exact he.symm.trans (by simp [VectorD])

theorem orthogonal [IsProbabilityMeasure ν] (hd : 2 ≤ d) (h : Standardizable ν)
    (hn : Nonsingular ν) (U : StrongDual ℝ (VectorD d)) (hu : ν.map U = normal 1) :
    ∃ V : StrongDual ℝ (VectorD d), ν.map (U.prod V) = planar 1 := by
  have hg : IsGaussian ν := isGaussian_of_map_eq_gaussianReal fun L ↦ ⟨0,_,h L⟩
  have hm : MemLp id 2 ν := IsGaussian.hasGaussianLaw_id.memLp_two
  let C := covarianceBilinDual ν U
  have he : LinearMap.ker C.toLinearMap ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_self,dual_rank]
    exact hd
  obtain ⟨L,hL,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  obtain ⟨c,_,hc⟩ := standardize h hn hne
  let V := c • L
  have hj : HasGaussianLaw (fun x ↦ (U x,V x)) ν :=
    IsGaussian.hasGaussianLaw_id.map_fun (U.prod V)
  have hc' : covariance U V ν = 0 := by
    rw [← covarianceBilinDual_eq_covariance hm]
    change C (c • L) = 0
    rw [map_smul,show C L = 0 from hL,smul_zero]
  have hi := (hj.indepFun_of_covariance_eq_zero hc').map_prod_eq_prod_map_map
    U.continuous.measurable.aemeasurable V.continuous.measurable.aemeasurable
  rw [hu,show ν.map V = normal 1 from hc] at hi
  exact ⟨V,hi⟩

#print axioms orthogonal
end
end KiwiLean.P5e.Squash
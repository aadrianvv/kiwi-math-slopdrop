import KiwiLean.P5e.WedgePotential
import Mathlib.Tactic.FinCases

/-! Pull back a planar harmonic function along a real linear
isometry onto the complex plane. Both orientations are allowed. -/
namespace KiwiLean.P5e.Wedge
open Set Filter InnerProductSpace Laplacian
open scoped Topology
noncomputable section

variable (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ)

theorem laplace_chart (f : ℂ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (f ∘ e) x = Δ f (e x) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have he : iteratedFDeriv ℝ 2 (f ∘ e) x =
      (iteratedFDeriv ℝ 2 f (e x)).compContinuousLinearMap
        (fun _ ↦ e.toContinuousLinearEquiv.toContinuousLinearMap) := by
    have hh := e.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
      (x := x) (mem_univ _) 2
    simp only [preimage_univ,iteratedFDerivWithin_univ] at hh
    exact hh
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ e) b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.map e)]
  apply Finset.sum_congr rfl
  intro i _
  rw [he,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply congrArg (iteratedFDeriv ℝ 2 f (e x))
  funext j
  fin_cases j <;> rfl

theorem harmonic_chart {f : ℂ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (h : HarmonicAt f (e x)) : HarmonicAt (f ∘ e) x := by
  refine ⟨h.1.comp x e.toContinuousLinearEquiv.contDiff.contDiffAt,?_⟩
  have hh : ∀ᶠ y in 𝓝 x, Δ f (e y) = 0 := (e.continuous.tendsto x).eventually h.2
  filter_upwards [hh] with y hy
  exact (laplace_chart e f y).trans hy

#print axioms harmonic_chart
end
end KiwiLean.P5e.Wedge

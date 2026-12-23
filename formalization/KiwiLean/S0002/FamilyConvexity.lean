import KiwiLean.S0002.FamilyGaugeCore
set_option maxHeartbeats 20000
namespace KiwiLean.S0002.FamilyHessian
open PhysicalFourier Real Set NormedSpace Filter
open scoped Topology ContDiff
noncomputable section

theorem blend_even (s : ℝ) (x : E) : blend s (-x)=blend s x := by
  unfold blend
  rw [fEuclidean_even,map_neg]
  have neg4 (a:ℝ) : (-a)^4=a^4 := by ring
  simp only [Perturbation.rIn,Pi.neg_apply,neg4]

theorem blend_norm_triangle : ∀ᶠ ε : ℝ in 𝓝 0,∀s∈Icc (0:ℝ) 1,∀x y : E,
    familyGauge (fun p ↦ blend p.1 p.2) ε s (x+y)≤
      familyGauge (fun p ↦ blend p.1 p.2) ε s x+familyGauge (fun p ↦ blend p.1 p.2) ε s y :=
  family_norm_triangle (fun p:ℝ×E=>blend p.1 p.2) blend_smooth blend_even

#print axioms family_norm_triangle
#print axioms blend_norm_triangle
end
end KiwiLean.S0002.FamilyHessian

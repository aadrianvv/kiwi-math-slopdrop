import KiwiLean.S0002.FamilyConvexity
import KiwiLean.S0002.RadialConversions

set_option maxHeartbeats 15000
namespace KiwiLean.S0002.FamilyHessian
noncomputable section
open PhysicalFourier Pullback Set Filter
open scoped Topology
/-- Uniform in the interpolation parameter. This bundle supplies the genuine
norm, homogeneity, equivalence constants, and two inverse radial identities. -/
theorem actual_blend_norm_family : ∀ᶠ ε : ℝ in 𝓝 0,∀s∈Icc (0:ℝ) 1,
    Nonempty (GaugePathData (blend s) ε) := by
  filter_upwards [blend_norm_triangle] with ε h
  intro s hs
  let f : E→ℝ×E := fun x=>(s,x)
  have cm : Continuous f := continuous_const.prodMk continuous_id
  have cont : Continuous (blend s) := blend_smooth.continuous.comp cm
  apply gauge_path_data (blend s) cont (blend_even s) ε
  change ∀x y:E,familyGauge (fun p:ℝ×E=>blend p.1 p.2) ε s (x+y)≤familyGauge (fun p:ℝ×E=>blend p.1 p.2) ε s x+familyGauge (fun p:ℝ×E=>blend p.1 p.2) ε s y
  exact h s hs

theorem blend_one_eq : blend 1=fEuclidean := by funext x;simp [blend]
theorem blend_zero_eq : blend 0=(fun x:E=>Perturbation.rIn (1/2) (xyz x)) := by funext x;simp [blend]

/-- The actual positive perturbation, not an arbitrary abstract gauge. -/
theorem actual_positive_norm_data : ∀ᶠ ε : ℝ in 𝓝 0,Nonempty (GaugePathData fEuclidean ε) := by
  filter_upwards [actual_blend_norm_family] with ε family
  simpa only [blend_one_eq] using family 1 ⟨zero_le_one,le_rfl⟩

/-- The actual negative quartic endpoint (its named-frame alias in NegativeTrial is definitionally equal). -/
theorem actual_r_norm_data : ∀ᶠ ε : ℝ in 𝓝 0,Nonempty (GaugePathData (fun x:E=>Perturbation.rIn (1/2) (xyz x)) ε) := by
  filter_upwards [actual_blend_norm_family] with ε family
  simpa only [blend_zero_eq] using family 0 ⟨le_rfl,zero_le_one⟩

#print axioms actual_positive_norm_data
#print axioms actual_r_norm_data
#print axioms actual_blend_norm_family
end
end KiwiLean.S0002.FamilyHessian

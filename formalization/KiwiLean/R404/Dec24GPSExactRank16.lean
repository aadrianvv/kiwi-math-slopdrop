import KiwiLean.R404.Dec24GPSRank16Provider

/-! Type-checked prefix projection for reuse of the independently pinned
rank-16 provider. Its unrelated graph and diameter conclusions remain opaque. Not an axiom or a claim that its full donor closure was
recompiled as part of this lightweight comparison. -/
noncomputable section
namespace KiwiLean.R404.Triangular.AreaAmplitude
open Filter Real KiwiLean.R398 KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem gps_area_of_exact_rank16_endpoint {tail : ℝ → ℝ → ℝ → Prop} (prior :
    ∃ η cstar cdiam : ℝ, 0 < η ∧ 0 < cstar ∧ 0 < cdiam ∧ UniformPrefactor cstar η ∧
      tail η cstar cdiam) :
    ∃ k : ℝ, 0 < k ∧ (∀ r : ℝ, 0 < r → 0 < gpsAreaBox r) ∧
      Tendsto (fun r : ℝ => r^oneArmExponent * gpsAreaBox r) atTop (𝓝 k) := by
  obtain ⟨η,c,d,hη,hc,_,hu,_⟩ := prior
  exact ⟨_,square_amplitude_from_uniform hc hη hu⟩

#print axioms gps_area_of_exact_rank16_endpoint
end KiwiLean.R404.Triangular.AreaAmplitude
end

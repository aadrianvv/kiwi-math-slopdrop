import KiwiLean.R404.Dec24CriticalBoxArms

/-! Projection of the literal disk conclusion of the existing rank-16
one-arm theorem; no assumption on a graph-ball normalization. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Filter KiwiLean.R398.Arm
open scoped Topology

theorem disk_limit_of_rank16_prefix {tail : ℝ → ℝ → ℝ → Prop}
    (prior : ∃ η d g : ℝ, 0<η ∧ 0<d ∧ 0<g ∧
      UniformPrefactor d η ∧ DiskPrefactor d (min η 1) ∧ tail η d g) :
    ∃ d : ℝ, 0<d ∧ Tendsto (fun r : ℝ => r^armExponent*diskProb r) atTop (𝓝 d) := by
  obtain ⟨η,d,g,hη,hd,_,_,one,_⟩ := prior
  exact ⟨d,hd,one.limit (lt_min hη one_pos)⟩

#print axioms disk_limit_of_rank16_prefix
end KiwiLean.R404.Triangular
end

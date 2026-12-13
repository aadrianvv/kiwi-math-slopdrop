import KiwiLean.P6b.ProfileSaturation
import KiwiLean.P6b.ProbeGraph

/-! The sharp moving lattice upper bound, uniform over every finite
vertex type, without a lower-score or a density-convergence assumption. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6a KiwiLean.P6b.Extremes KiwiLean.P6b.Fibers Filter
open scoped Topology
noncomputable section

theorem profile_graph_envelope {H : ℝ → ℝ} {t : ℕ} {p ε : ℝ}
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Envelope n (cap p n) ((1+ε)*profileMax t p n*movingB t H p n) := by
  by_contra hb
  obtain ⟨g,ρ,hρ,hn,hx,hcap,hs,hr,hbad⟩ := profile_counterexample h ht hl hu hε hb
  have hh := profile_graph_sequence (V := fun j ↦ (g j).V) h ht hl hu
    (fun j ↦ (g j).graph) hn hx (Eventually.of_forall hcap) hρ hs hρ hr hε
  obtain ⟨j,h₁,h₂⟩ := (hbad.and hh).exists
  exact h₁.not_ge h₂

#print axioms profile_graph_envelope
end
end KiwiLean.P6b.Spread

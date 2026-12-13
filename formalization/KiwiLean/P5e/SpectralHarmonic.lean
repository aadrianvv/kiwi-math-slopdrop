import KiwiLean.P5e.SpectralClassical
import KiwiLean.P5e.PriceSmooth

/-! Local sphere means and classical harmonicity are equivalent in the
complement of any closed obstacle. -/
namespace KiwiLean.P5e.Cone.Mesh
open Metric Set InnerProductSpace
variable {d : ℕ} [Nonempty (Fin d)] {K : Set (Space d)} {f : Space d → ℝ}

theorem sphereMean_iff_harmonic (hk : IsClosed K) (hf : Continuous f) :
    SphereMean K f ↔ HarmonicOnNhd f Kᶜ := by
  refine ⟨fun h z hz ↦ ?_, sphereMean_of_harmonic hf⟩
  have hc := h.smooth hk hf
  refine ⟨hc.contDiffAt (hk.isOpen_compl.mem_nhds hz),?_⟩
  filter_upwards [hk.isOpen_compl.mem_nhds hz] with y hy
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hk.isOpen_compl.mem_nhds hy)
  exact h.center hf hr hb (hc.mono (ball_subset_closedBall.trans hb))

#print axioms sphereMean_iff_harmonic
end KiwiLean.P5e.Cone.Mesh

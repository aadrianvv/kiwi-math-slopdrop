import KiwiLean.R400.BEJordanInputs
import TauCeti.Analysis.Complex.Conformal.Jordan.UpperHalfPlane

/-!
# Boundary-extended conformal map for BE's compact quadrilateral

This optional adapter uses the actual Carathéodory theorem in TauCeti
(Apache 2.0) at commit 1f9b4414105d86e487a4ac4c3d3397076a44d0d2.
The frontier homeomorphism of the specific Bergweiler–Eremenko domain is
proved independently in `BEJordanBoundary`; no boundary extension is an
input to the theorem below.

The normalization fixes the point at infinity in the compact coordinate.
The two finite real prevertices have not yet been affinely normalized.
-/

namespace KiwiLean.R400.BEFromTauCeti

open Set Filter Topology Bornology Metric
open scoped Topology
open ReflectedSlit BEJordanBoundary BEJordanInputs

theorem compactDomain_isJordanCurve_frontier :
    TauCeti.IsJordanCurve (frontier compactDomain) := by
  obtain ⟨E⟩ := compactDomain_jordan_frontier
  exact ⟨E.symm.trans (TauCeti.sphereCircleHomeomorph (0 : ℂ) (r := 1) one_pos)⟩

/-- An actual chart in the compact target coordinate, holomorphic and
bijective on the upper half-plane. Its real boundary is bijective onto
the Jordan frontier minus the marked infinity point `0`. It takes this
omitted point as its limit at infinity in the closed upper half-plane. -/
theorem exists_compact_chart :
    ∃ f : ℂ → ℂ,
      ContinuousOn f {z : ℂ | 0 ≤ z.im} ∧ AnalyticOnNhd ℂ f upperHalf ∧
      BijOn f upperHalf compactDomain ∧
      BijOn f {z : ℂ | 0 ≤ z.im} (closure compactDomain \ {0}) ∧
      BijOn f {z : ℂ | z.im = 0} (frontier compactDomain \ {0}) ∧
      Tendsto f (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 0) := by
  obtain ⟨f, cont, holo, bij, closed, real, infinity⟩ :=
    TauCeti.exists_continuousOn_bijOn_upperHalfPlaneSet_of_isJordanCurve_frontier
      compactDomain_isOpen compactDomain_isConnected compactDomain_isBounded
      compactDomain_isJordanCurve_frontier zero_mem_compactDomain_frontier
  exact ⟨f, cont, holo.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet,
    bij, closed, real, infinity⟩

end KiwiLean.R400.BEFromTauCeti

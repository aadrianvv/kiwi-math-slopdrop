import KiwiLean.P5e.ConeCovariantInterval
import KiwiLean.P5e.SpectralExistence
import KiwiLean.P5e.SpectralToPrice
import KiwiLean.P5e.PriceRange
import KiwiLean.P5e.ClassicalSpectrum

/-! The cone inequalities at the actual first Dirichlet eigenvalue.
The spherical domain is the complement of the whitened cone on the
unit sphere. Neither existence of a mode nor an exit law is assumed. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory Filter KiwiLean.P5d KiwiLean.P5e.Squash RestartD
open KiwiLean.P5e.Cone.Mesh
open scoped Topology
noncomputable section

variable {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {K : Set (Euclid d)} {v : Euclid d}

/-- In standard coordinates the classical first eigenvalue is attained
by a positive eigenfunction. Its positive characteristic root gives
two-sided exit bounds for every negative interior starting point. -/
theorem spectral_exit (hd : 2 ≤ d) (hk : Pointed K) (hv : v ∈ interior K) :
    IsLeast (dirichletSpectrum K) (firstDirichlet K) ∧
    (∃ φ, DirichletMode K (firstDirichlet K) φ ∧
      ∀ u : Directions d, u.val ∉ K → 0 < φ u) ∧
    0 < Cone.spectralDegree d (firstDirichlet K) ∧
    Cone.spectralDegree d (firstDirichlet K) ≤ 1 ∧
    Cone.ExitPower (Cone.spectralDegree d (firstDirichlet K))
      (fun t ↦ (Law (standard d)).real (survives (toEuclidean d) v K t)) := by
  let _ : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have hn := ne_zero_of_interior hd hk hv
  obtain ⟨r,H,hm⟩ := Cone.Caps.ballMode hk hv hn
  have h := hm.price hk (interior_subset hv) hn
  obtain ⟨hl,_,he,hφ,hpos⟩ := h.classical_first hd hk (interior_subset hv)
  obtain ⟨hp,hp'⟩ := h.range hk (interior_subset hv)
  rw [he]
  exact ⟨hl,⟨_,hφ,hpos⟩,hp,hp',h.exit_power hk hp hp'⟩

/-- The order on the left of the cell-count limit is the original
cone. The inverse covariance square root acts only on the cone in the
Dirichlet problem. This is the strict interval for the exponent of
the mean dyadic Brownian chain count. -/
theorem ranked_interval (hd : 2 ≤ d) (hs : S.PosDef) (hk : Pointed K)
    (hi : (interior K).Nonempty) :
    IsLeast (dirichletSpectrum (whiten S '' K)) (firstDirichlet (whiten S '' K)) ∧
    Tendsto (fun m : ℕ ↦ Real.logb 2 (avg ((toEuclidean d) ⁻¹' K) (wiener S) m) / m)
      atTop (𝓝 (exponent ((toEuclidean d) ⁻¹' K) (wiener S))) ∧
    Cone.spectralDegree d (firstDirichlet (whiten S '' K))/2 <
      exponent ((toEuclidean d) ⁻¹' K) (wiener S) ∧
    exponent ((toEuclidean d) ⁻¹' K) (wiener S) < 1/2 := by
  obtain ⟨v,hv⟩ := hi
  have ht := (euclidean_transport hk hv (ne_zero_of_interior hd hk hv)).1
  obtain ⟨hl,_,hp,hp',he⟩ := spectral_exit hd (white_pointed hs hk) (white_interior hs hv)
  rw [← whiteCone_image hs K]
  exact ⟨hl,growth ht (wiener_spec S),covariant_interval hd hs hk hv hp hp' he⟩

#print axioms spectral_exit
#print axioms ranked_interval
end
end KiwiLean.P5e.KOrder

import KiwiLean.P5e.PolarSpectrum
import KiwiLean.P5e.SpectralHarmonic

/-! Equality with the signed classical Dirichlet spectrum, followed by
the first-eigenvalue identity. The spectral value is a minimum, with a
positive interior eigenfunction, not just an infimum or lower bound. -/
namespace KiwiLean.P5e.Cone.Mesh
open KiwiLean.P5e.Squash
noncomputable section

variable {d : ℕ} {K : Set (Space d)} {p : ℝ} {f : Space d → ℝ} {v : Space d}

theorem HarmonicPrice.classical_spectrum (h : HarmonicPrice K v p f)
    (hd : 2 ≤ d) (hk : Pointed K) (hv : v ∈ K) :
    dirichletSpectrum K = meanSpectrum K := by
  let _ : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  exact h.polar_spectrum hd hk hv (fun _ hg ↦ sphereMean_iff_harmonic hk.closed hg)

theorem HarmonicPrice.classical_first (h : HarmonicPrice K v p f)
    (hd : 2 ≤ d) (hk : Pointed K) (hv : v ∈ K) :
    IsLeast (dirichletSpectrum K) (firstDirichlet K) ∧
    firstDirichlet K = p*(p+(d:ℝ)-2) ∧ spectralDegree d (firstDirichlet K) = p ∧
    DirichletMode K (firstDirichlet K) (angularPart f) ∧
    ∀ u : Directions d, u.val ∉ K → 0 < angularPart f u := by
  let _ : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  obtain ⟨hh,hp⟩ := h.first hd hk hv
  rw [← h.classical_spectrum hd hk hv] at hh
  have he : firstDirichlet K = p*(p+(d:ℝ)-2) := hh.csInf_eq
  rw [he]
  exact ⟨hh,rfl,hp,h.mode.dirichlet_of_harmonic hk
    ((sphereMean_iff_harmonic hk.closed h.cont).mp h.mean),
    fun u hu ↦ (h.positive u.val).mp hu⟩

#print axioms HarmonicPrice.classical_spectrum
#print axioms HarmonicPrice.classical_first
end
end KiwiLean.P5e.Cone.Mesh

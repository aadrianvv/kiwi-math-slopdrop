import KiwiLean.P5e.SpectralSurfaceMean
import KiwiLean.P5e.PriceSurvival

namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set Real Mellin
open scoped ENNReal
noncomputable section

variable {d : ℕ} [Nonempty (Fin d)] {K : Set (Mesh.Space d)}
    {r : ℝ} {H : Mesh.Space d → ℝ} {v : Mesh.Space d}

theorem BallMode.price (h : BallMode K r H) (hk : Squash.Pointed K)
    (hv : v ∈ K) (hn : v ≠ 0) :
    Mesh.HarmonicPrice K v (-log r / log 2)
      (fun z ↦ (coneProfile H r (-v))⁻¹ * coneProfile H r z) := by
  let F := coneProfile H r
  have hc : Continuous F := h.profile_continuous
  have hf : 0 < F (-v) := h.profile_positive hk (fun he ↦ hn (hk.pointed _ hv he))
  have hz (x : Mesh.Space d) (hx : x ∈ K) : coneProfile H r x = 0 := h.profile_zero hk hx
  refine ⟨continuous_const.mul hc, ?_, ?_, inv_mul_cancel₀ hf.ne', ?_, ?_⟩
  · intro z
    by_cases hw : z ∈ K
    · simp [hz _ hw]
    exact (mul_pos (inv_pos.mpr hf) (h.profile_positive hk hw)).le
  · intro z
    constructor
    · exact fun hz ↦ mul_pos (inv_pos.mpr hf) (h.profile_positive hk hz)
    · intro hp hz'
      simp [hz _ hz'] at hp
  · intro a ha z
    change (F (-v))⁻¹ * F (a • z) = a ^ (-log r / log 2) * ((F (-v))⁻¹ * F z)
    unfold F
    rw [h.profile_homogeneous ha z]
    ring
  · intro z t ht hb
    exact h.surface_mean hk _ z ht hb

#print axioms BallMode.price
end
end KiwiLean.P5e.Cone.Caps

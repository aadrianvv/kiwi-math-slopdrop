import KiwiLean.R404.TriangularRecenteredReservoirMass
import KiwiLean.R404.TriangularFixedCircuitEq15
import KiwiLean.R404.ReservoirProductInversion

/-! Transport §7 to the actual law of a selected reservoir at any
center, in the centered representation used by §9 inversion. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter Complex
open scoped ENNReal Classical Real ProbabilityTheory

namespace KiwiLean.R404

theorem norm_centeredPhaseMean_eq_latticePhase (μ : Measure ℕ) (θ v : ℝ) :
    ‖centeredPhaseMean μ θ v‖ = ‖∫ k, latticePhase θ k ∂μ‖ := by
  rw [centeredPhaseMean_eq,norm_mul,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

namespace Triangular

theorem exists_wiredMassLaw_eq15 {K k c ε c₁ c₂ c₃ : ℝ}
    (hK : 0 ≤ K) (hk : 0 < k) (hc : 0 < c) (hε : 0 < ε)
    (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃) :
    ∃ a > 0, ∃ D ≥ 1, ∀ {l : ℕ}, 24000 ≤ l →
      ∀ {center : Site} (C : AnnularCandidate center l)
        {ι : Type*} (G : ReservoirGeometry ι) (i : ι),
      G.interior i = C.inside → G.boundary i = C.boundary →
      ∀ (p : Set.Icc (0:ℝ) 1), ε ≤ (p:ℝ) → ε ≤ 1 - (p:ℝ) →
      FixedCircuitEq15Inputs C.recenter p K k c c₁ c₂ c₃ →
      ∀ (u v : ℝ), |u| ≤ π*(l:ℝ)^volumeExponent →
      let φ := centeredPhaseMean (G.wiredMassLaw i p) (u/(l:ℝ)^volumeExponent) v
      ‖φ‖ ≤ 1-a*min (u^2) 1 ∧ ‖φ‖ ≤ D*Real.exp (-a*|u|^(1/volumeExponent)) := by
  obtain ⟨a,ha,D,hD,H⟩ := exists_fixedInterior_eq15 hK hk hc hε h₁ h₂ h₃
  refine ⟨a,ha,D,hD,?_⟩
  intro l hl center C ι G i hI hB p hp hp' hOrd u v hu
  let seed := C.recenter.val.vertex 0
  have hs : seed ∈ C.recenter.boundary := ⟨0,rfl⟩
  let θ := u/(l:ℝ)^volumeExponent
  have he : ‖centeredPhaseMean (G.wiredMassLaw i p) θ v‖ =
      ‖∫ ω, latticePhase θ (C.recenter.fixedInteriorCount seed ω) ∂siteLaw p‖ := by
    rw [norm_centeredPhaseMean_eq_latticePhase, C.recentered_wiredMassLaw_eq_fixedInterior G i hI hB hs p,
      integral_map (C.recenter.measurable_fixedInteriorCount seed).aemeasurable
        (measurable_of_countable (latticePhase θ)).aestronglyMeasurable]
  have h := H hl C.recenter hs p hp hp' hOrd u hu
  dsimp only at h ⊢
  rwa [he]

#print axioms exists_wiredMassLaw_eq15
end Triangular
end KiwiLean.R404

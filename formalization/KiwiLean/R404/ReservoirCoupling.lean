import KiwiLean.R404.ReservoirEnvelope
import KiwiLean.R404.ReservoirPhaseGap

/-! FISHER §3–4: extract the conditional phase gap from an explicit
coupling of lattice laws. The central resampling geometry and the
probability of the cut window are separate typed inputs. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function Finset
open scoped ENNReal Real ProbabilityTheory

namespace KiwiLean.R404

/-- A coupling-level test for two competing hidden masses. -/
def phaseWindow (θ b : ℝ) : Set (ℕ × ℕ) :=
  {u | b ≤ |θ * ((u.1 : ℝ) - (u.2 : ℝ))| ∧ |θ * ((u.1 : ℝ) - (u.2 : ℝ))| ≤ π}

/-- A distinct coupling probability space is permitted in each record.
Its first marginal must be the exact original marginal, and its second
must have density at most C relative to that marginal. -/
def PhaseCouplingCertificate (ν : Measure ℕ) (θ b C δ : ℝ) : Prop :=
  ∃ γ : Measure (ℕ × ℕ), IsProbabilityMeasure γ ∧ Measure.map Prod.fst γ = ν ∧
    Measure.map Prod.snd γ ≤ ENNReal.ofReal C • ν ∧ δ ≤ γ.real (phaseWindow θ b)

/-- FISHER (5) with real lower and upper mass cutoffs, giving a phase
certificate at a frequency in the stated moderate-frequency window. -/
theorem phaseCouplingCertificate_of_size_window {ν : Measure ℕ} {γ : Measure (ℕ × ℕ)}
    [IsProbabilityMeasure γ] {θ b C δ lo hi : ℝ}
    (hfirst : Measure.map Prod.fst γ = ν) (hsecond : Measure.map Prod.snd γ ≤ ENNReal.ofReal C • ν)
    (hlo : 0 ≤ lo) (hθlo : b ≤ |θ| * lo) (hθhi : |θ| * hi ≤ π)
    (sep : δ ≤ γ.real {u : ℕ × ℕ | lo ≤ (u.1 : ℝ) - (u.2 : ℝ) ∧ (u.1 : ℝ) - (u.2 : ℝ) ≤ hi}) :
    PhaseCouplingCertificate ν θ b C δ := by
  refine ⟨γ, inferInstance, hfirst, hsecond, sep.trans (measureReal_mono ?_)⟩
  intro u hu
  obtain ⟨hul, huh⟩ := hu
  change b ≤ |θ * ((u.1 : ℝ) - (u.2 : ℝ))| ∧ |θ * ((u.1 : ℝ) - (u.2 : ℝ))| ≤ π
  rw [abs_mul, abs_of_nonneg (hlo.trans hul)]
  exact ⟨hθlo.trans (mul_le_mul_of_nonneg_left hul (abs_nonneg _)),
    (mul_le_mul_of_nonneg_left huh (abs_nonneg _)).trans hθhi⟩

/-- FISHER §3's bounded-scale frequency argument: if two consecutive
integer values each have mass at least τ, the independent product is
a coupling certificate for all b ≤ |θ| ≤ π, including π itself. -/
theorem phaseCouplingCertificate_of_consecutive {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (n : ℕ) {θ b C τ : ℝ} (hC : 1 ≤ C) (hτ : 0 ≤ τ) (hθlo : b ≤ |θ|) (hθhi : |θ| ≤ π)
    (h₁ : τ ≤ ν.real {n}) (h₂ : τ ≤ ν.real {n+1}) :
    PhaseCouplingCertificate ν θ b C (τ ^ 2) := by
  refine ⟨ν.prod ν, inferInstance, by simp, ?_, ?_⟩
  · rw [Measure.map_snd_prod, measure_univ, one_smul]
    have hc : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hC
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left zero_le hc
  · have sub : ({n+1} : Set ℕ) ×ˢ ({n} : Set ℕ) ⊆ phaseWindow θ b := by
      rintro ⟨i,j⟩ ⟨hi,hj⟩
      change i = n+1 at hi
      change j = n at hj
      subst i j
      change b ≤ |θ * (((n+1 : ℕ) : ℝ) - (n : ℝ))| ∧
        |θ * (((n+1 : ℕ) : ℝ) - (n : ℝ))| ≤ π
      have hh : ((n+1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hh, mul_one]
      exact ⟨hθlo, hθhi⟩
    exact (by
      calc
        τ ^ 2 = τ * τ := sq τ
        _ ≤ ν.real {n+1} * ν.real {n} := mul_le_mul h₂ h₁ hτ measureReal_nonneg
        _ = _ := (measureReal_prod_prod (μ := ν) (ν := ν) _ _).symm : _ ≤
          (ν.prod ν).real (({n+1} : Set ℕ) ×ˢ ({n} : Set ℕ))).trans (measureReal_mono sub)

theorem uniform_measure_phase_gap_of_certificates {b C δ : ℝ}
    (hb : 0 < b) (hπ : b ≤ π) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ κ > 0, ∀ {ν : Measure ℕ} {θ : ℝ}, PhaseCouplingCertificate ν θ b C δ →
      ‖∫ n, latticePhase θ n ∂ν‖ ≤ Real.exp (-κ) := by
  obtain ⟨κ, hκ, hgap⟩ := uniform_phase_gap_of_dominated_couplings hb hπ hC hδ
  refine ⟨κ, hκ, ?_⟩
  rintro ν θ ⟨γ, hγ, hfst, hsnd, hsep⟩
  have : IsProbabilityMeasure γ := hγ
  rw [← hfst, integral_map measurable_fst.aemeasurable
    (measurable_of_countable (latticePhase θ)).aestronglyMeasurable]
  exact hgap (μ := γ) (X := Prod.fst) (X' := Prod.snd) measurable_fst measurable_snd
    (hfst ▸ hsnd) θ hsep

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Data for FISHER §3–4 before the one-reservoir Fourier estimate:
exterior record partition, bad-record volume, and actual dominated
couplings of the hidden mass laws. -/
structure CoupledReservoirInputs (μ : Measure Ω) (S : Set Ω) (V : Ω → ℕ∞)
    (r a d b C δ η c s₀ Cmass Cbad : ℝ) : Prop where
  mass_le : μ.real (finiteShell S V) ≤ Cmass * r ^ (-a)
  records : ∀ θ ∈ Icc (-π) π, s₀ < r * |θ| ^ (1 / d) →
    ∃ (m : ℕ) (R : ReservoirPartition μ S V (Fin m)),
      (∀ i, μ (R.record i) ≠ 0 → ∀ k,
        PhaseCouplingCertificate (Measure.map (R.hiddenMass i k) μ[|R.record i]) θ b C δ) ∧
      μ.real (R.badEvent (η * (r * |θ| ^ (1 / d)))) ≤
        Cbad * r ^ (-a) * Real.exp (-(c * (r * |θ| ^ (1 / d))))

/-- The gap rate depends only on b, C and δ; not on the percolation
parameter, shell radius, subset of attached circuits, or record. -/
theorem uniform_reservoir_inputs_of_couplings {b C δ : ℝ}
    (hb : 0 < b) (hπ : b ≤ π) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ κ > 0, ∀ {μ : Measure Ω} {S : Set Ω} {V : Ω → ℕ∞}
      {r a d η c s₀ Cmass Cbad : ℝ},
      CoupledReservoirInputs μ S V r a d b C δ η c s₀ Cmass Cbad →
      FiniteReservoirInputs μ S V r a d κ η c s₀ Cmass Cbad := by
  obtain ⟨κ, hκ, hgap⟩ := uniform_measure_phase_gap_of_certificates hb hπ hC hδ
  refine ⟨κ, hκ, ?_⟩
  intro μ S V r a d η c s₀ Cmass Cbad I
  refine ⟨I.mass_le, ?_⟩
  intro θ hθ h
  obtain ⟨m, R, couplings, bad⟩ := I.records θ hθ h
  refine ⟨m, R, ?_, bad⟩
  intro i hi k
  have h := hgap (couplings i hi k)
  rwa [integral_map (R.measurable_hidden i k).aemeasurable
    (measurable_of_countable (latticePhase θ)).aestronglyMeasurable] at h

#print axioms phaseCouplingCertificate_of_consecutive
#print axioms uniform_measure_phase_gap_of_certificates
#print axioms uniform_reservoir_inputs_of_couplings

end KiwiLean.R404

import KiwiLean.P6b.IrrationalPhase
import KiwiLean.P6b.PhaseBounds
import KiwiLean.P6b.SharpGraph

/-! P6b §4: irrationality selects a common saturating subsequence for
the two extension extrema, and gives equality in both one-sided limits. -/
namespace KiwiLean.P6b.Extremes
open KiwiLean.P6a KiwiLean.P6b.Deletion Filter
open scoped Topology
noncomputable section

variable {H : ℝ → ℝ} {t : ℕ} {p : ℝ}

theorem irrational_saturation (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (hs : SharpAt t H p)
    (hi : Irrational (smallMass t p)) :
    ∃ N : ℕ → ℕ, StrictMono N ∧
      Tendsto (plusRatio t H p ∘ N) atTop (𝓝 1) ∧
      Tendsto (minusRatio t H p ∘ N) atTop (𝓝 1) := by
  obtain ⟨N,hN,hf⟩ := largeMass_phase_zero ht hl hu hi
  exact ⟨N,hN,phase_zero h ht hl hu hs hN.tendsto_atTop hf⟩

theorem irrational_limits (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (hs : SharpAt t H p)
    (hi : Irrational (smallMass t p)) :
    limsup (plusRatio t H p) atTop = 1 ∧ liminf (minusRatio t H p) atTop = 1 := by
  obtain ⟨N,hN,hf⟩ := largeMass_phase_zero ht hl hu hi
  exact phase_limits h ht hl hu hs hN.tendsto_atTop hf

/-- The irrational subsequence for the actual extremal posets. -/
theorem irrational_extremal_limits (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hi : Irrational (smallMass t p)) :
    (∃ N : ℕ → ℕ, StrictMono N ∧
      Tendsto (plusRatio t H p ∘ N) atTop (𝓝 1) ∧
      Tendsto (minusRatio t H p ∘ N) atTop (𝓝 1)) ∧
    limsup (plusRatio t H p) atTop = 1 ∧ liminf (minusRatio t H p) atTop = 1 :=
  ⟨irrational_saturation h ht hl hu (sharp_graph_volume h ht hl hu) hi,
    irrational_limits h ht hl hu (sharp_graph_volume h ht hl hu) hi⟩

#print axioms irrational_extremal_limits
#print axioms irrational_saturation
#print axioms irrational_limits
end
end KiwiLean.P6b.Extremes

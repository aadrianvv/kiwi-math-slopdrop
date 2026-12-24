import KiwiLean.R404.Dec24GPSBlockOccupationMixing
import KiwiLean.R404.Dec24GPSRank16RSWInputs

/-! Discharge the ordinary circuit and planar inputs from the published
rank-16 library. No area law or conditional comparison is assumed. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped ENNReal Classical

theorem critical_conditioned_block_mixing : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ {ℓ : ℝ}, 1 ≤ ℓ →
    ∀ {b N : ℕ}, 5 ≤ b → 200*ℓ ≤ (b:ℝ) → b ≤ N → ∀ {U V : Set Site},
    Domain U → Domain V → boxAround 0 N ⊆ U → boxAround 0 N ⊆ V →
    ∀ B : Set (inner ℓ → Bool), MeasurableSet B →
      |(reachLaw U (100*ℓ)).real (occupiedPattern U (inner ℓ) ⁻¹' B) -
       (reachLaw V (100*ℓ)).real (occupiedPattern V (inner ℓ) ⁻¹' B)| ≤
        q^(Nat.log 1024 (N/b)) := by
  obtain ⟨p,hp⟩ := actual_area_rsw
  obtain ⟨c,hc⟩ := hp.annularSearch
  have hb := circuitFailureFactor_bounds hp.attachment hc
  refine ⟨_,hb.1,hb.2,?_⟩
  intro ℓ lp b N b0 bc bn U V u v inU inV B mb
  exact block_occupation_mixing hp.attachment hc actual_area_exterior lp b0 bc bn u v inU inV B mb

#print axioms critical_conditioned_block_mixing
end KiwiLean.R404.GPSOccupation
end


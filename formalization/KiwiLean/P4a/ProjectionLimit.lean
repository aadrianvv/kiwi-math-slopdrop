import KiwiLean.P4a.PairProjection
import KiwiLean.P4a.ExpandOrdinary
import KiwiLean.P4a.ExpandFiltered

/-! Equivalence and square density for the full endpoint law on a pair of
countable coordinate spaces, from exact projected laws and a uniform
enlargement of the correlation matrix. -/
namespace KiwiLean.P4a
open MeasureTheory ProbabilityTheory Matrix Real Finset
open scoped ENNReal
noncomputable section

variable {ι : Type} {κ : ℕ → Type} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    {μ ν : Measure ((ι → ℝ) × (ι → ℝ))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem projected_equivalence (e : ∀ n, κ n → ι) (A : ∀ n, Matrix (κ n) (κ n) ℝ)
    (hmono : ∀ n m, n ≤ m → ∀ i, ∃ j, e m j = e n i)
    (hgen : ∀ i : ι, ∃ n j, e n j = i)
    (hμ : ∀ n, HasLaw (pairRestrict (e n)) (Finite.base (κ n ⊕ κ n)) μ)
    (hν : ∀ n, HasLaw (pairRestrict (e n)) (Finite.law (joint (A n))) ν)
    (hpd : ∀ n, (joint (A n)).PosDef)
    (hdet : ∀ n, (joint (A n)).det ≤ 1)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ n, (∫⁻ x, (Finite.likelihood (joint (A n)) x)^2
      ∂Finite.base (κ n ⊕ κ n)) ≤ ENNReal.ofReal C)
    (hs : ∃ c δ : ℝ, 1 < c ∧ 0 < δ ∧ ∀ n, (joint (c • A n)).PosDef ∧
      δ ≤ (joint (c • A n)).det) : EquivalentL2 μ ν := by
  obtain ⟨C,_,hC⟩ := hb
  obtain ⟨c,δ,hc,hδ,he⟩ := hs
  exact Finite.exhaustion (fun n ↦ pairRestrict (e n)) (fun n ↦ joint (A n))
    (fun n ↦ pairRestrict_meas _) (pair_mono hmono) (pair_generated hgen) hμ hν hpd
    (sub_pos.mpr hc) hC (fun n ↦ Finite.joint_negative_bound hc
      (hpd n) (hdet n) (he n).1 hδ (he n).2)

#print axioms projected_equivalence
end
end KiwiLean.P4a

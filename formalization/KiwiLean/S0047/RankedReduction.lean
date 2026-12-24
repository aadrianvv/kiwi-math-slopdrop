import KiwiLean.S0047.ExteriorNearRows
import KiwiLean.S0047.SignMultiplicityLocation

/-! Exact reduction of the ranked all-degree theorem: for a fixed self-conjugate
source, the positive ranks of the two sectors at each nonexceptional target are the
**only** outstanding conditions. None of the three forced absences, sign parity, or
universality is encoded as an unverified hypothesis. -/
namespace KiwiLean.S0047
open OAI.Saxl

/-- All conclusions of the ranked witness, including the refined location of sign. -/
structure OptimalSplitSource {n : ℕ} {α : YoungDiagram} (a : Tableau n α) : Prop where
  self_conjugate : α.transpose = α
  double_required : ∀ (μ : YoungDiagram) (t : Tableau n μ), ExteriorRequired μ →
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false
  near_rows : ∀ (μ : YoungDiagram) (t : Tableau n μ),
    μ.colLen 0 = 1 ∨ μ.colLen 0 = 2 ∧ μ.rowLen 1 ≤ 2 →
    0 < signedMultiplicity a t true ∧ signedMultiplicity a t false = 0
  sign_only : ∀ (μ : YoungDiagram) (t : Tableau n μ), μ.rowLen 0 = 1 →
    signedMultiplicity a t (signFlip α) = 1 ∧ signedMultiplicity a t (!(signFlip α)) = 0
  ordinary_universal : ∀ (μ : YoungDiagram) (t : Tableau n μ), 0 < kronecker a a t

attribute [local irreducible] signedMultiplicity OAI.Saxl.kronecker ExteriorRequired

/-- Valid uniformly in all degrees and on every self-conjugate source, not a proof
that the remaining nonexceptional positive tests hold for each n. -/
theorem optimal_iff_double_required {n : ℕ} (hn : 10 ≤ n) {α : YoungDiagram} (a : Tableau n α)
    (ha : α.transpose = α) : OptimalSplitSource a ↔
      ∀ (μ : YoungDiagram) (t : Tableau n μ), ExteriorRequired μ →
        0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false := by
  constructor
  · intro h; exact h.double_required
  · intro h
    have extc : ∀ (μ : YoungDiagram) (t : Tableau n μ), ExteriorRequired μ →
        0 < signedMultiplicity a t false := fun μ t ht => (h μ t ht).2
    exact ⟨ha,h,fun _ t hr => symmetric_only_of_optimal_exterior hn a ha extc t hr,
      fun _ t hc => self_conjugate_sign_location ha a t hc,fun _ t => universal_of_optimal_exterior hn a ha extc t⟩

#print axioms optimal_iff_double_required
end KiwiLean.S0047

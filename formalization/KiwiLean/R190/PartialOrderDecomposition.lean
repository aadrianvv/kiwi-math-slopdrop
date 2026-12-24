import KiwiLean.R190.TraceStageInterface
import KiwiLean.R190.TraceCoordinates
import KiwiLean.R190.BarrierFiniteCoordinates

/-!
# ABK decomposition for partial orders in arbitrary cardinality

Cardinal induction uses the actual continuous, small closure stages.
Their least-birth records give finite joint order-reflecting ordinal
coordinates. The genuine barrier theorem turns each fiber into a BQO.
-/

namespace KiwiLean.R190.PartialOrderDecomposition

open Set Cardinal TraceStageInterface
open scoped Cardinal

universe u

private def ColoredAt (c : Cardinal.{u}) : Prop :=
  ∀ (A : Type u) [PartialOrder A] [WellQuasiOrderedLE A],
    #A = c → Nonempty (FiniteOrdinalColoring A)

theorem finite_ordinal_coloring_exists (α : Type u) [PartialOrder α] [WellQuasiOrderedLE α] :
    Nonempty (FiniteOrdinalColoring α) := by
  have claim : ∀ c : Cardinal.{u}, ColoredAt c := by
    intro c
    have wf : WellFounded ((· < ·) : Cardinal.{u} → Cardinal.{u} → Prop) := wellFounded_lt
    refine wf.induction (C := ColoredAt) c ?_
    intro c ih
    unfold ColoredAt
    intro A _ _ cardEq
    by_cases small : #A ≤ ℵ₀
    · let : Countable A := Cardinal.mk_le_aleph0_iff.mp small
      exact ⟨FiniteOrdinalColoring.of_countable A⟩
    · have large : ℵ₀ < #A := lt_of_not_ge small
      let : Infinite A := Cardinal.aleph0_le_mk_iff.mp large.le
      let S := ordinalStages A
      have countBase (n : ℕ) : Nonempty (S.stage 0 n ↪ ℕ) := by
        let : Countable (S.stage 0 n) := initialStage_countable A n
        obtain ⟨f,hf⟩ := exists_injective_nat (S.stage 0 n)
        exact ⟨⟨f,hf⟩⟩
      have layerColor (n : ℕ) (a : Ordinal.{u}) : Nonempty (FiniteOrdinalColoring (S.layer a n)) := by
        let : WellQuasiOrderedLE (S.layer a n) := ⟨fun seq => by
          obtain ⟨i,j,before,ordered⟩ :=
            wellQuasiOrdered_le (fun k => (seq k).1)
          exact ⟨i,j,before,ordered⟩⟩
        have card_lt : #(S.layer a n) < c := cardEq ▸ stageLayer_card_lt A large a n
        exact ih _ card_lt (S.layer a n) rfl
      let I : BirthRecordInputs S :=
        ⟨ordinalTraces A, fun n => Classical.choice (countBase n),
          fun n a => Classical.choice (layerColor n a)⟩
      exact ⟨I.coloring 0⟩
  exact claim (#α) α rfl

theorem sigma_betterQuasiOrderedLE_partialOrder (α : Type u) [PartialOrder α]
    [WellQuasiOrderedLE α] : ∃ c : α → ℕ, ∀ j, BetterQuasiOrderedLE {x // c x = j} := by
  let C := Classical.choice (finite_ordinal_coloring_exists α)
  exact ⟨C.color, fun j => betterQuasiOrderedLE_of_reflects_ordinal_coordinates
    (C.coordinates j) (C.reflects j)⟩

end KiwiLean.R190.PartialOrderDecomposition

import KiwiLean.R190.OrdinalTraceStages
import KiwiLean.R190.BirthStages

/-! # The real small, continuous ABK stages satisfy the birth interfaces -/

namespace KiwiLean.R190.TraceStageInterface

open Set Cardinal TaggedTraceTower OrdinalTraceStages
open scoped Cardinal

universe u

noncomputable section

variable (α : Type u) [PartialOrder α] [WellQuasiOrderedLE α] [Infinite α]

def ordinalStages : ContinuousOrdinalStages.{u,u} (Level α) where
  stage := stage α
  monotone := stage_mono α
  covers := stages_cover α
  continuous := stage_continuous α

def ordinalTraces : RelativeStageTraces (ordinalStages α) where
  contains n x D := x ∈ (show CountablyDirectedLowerSet (Level α n) from D)
  inclusion n {D E} h x hx := by
    change ((show CountablyDirectedLowerSet (Level α n) from D) : Set (Level α n)) ⊆
      ((show CountablyDirectedLowerSet (Level α n) from E) : Set (Level α n)) at h
    exact h hx
  exists_trace n a x := stage_relative_trace α a n x

theorem initialStage_countable (n : ℕ) : Countable ((ordinalStages α).stage 0 n) :=
  stage_zero_countable α n

theorem stageLayer_card_lt (unbounded : ℵ₀ < #α) (a : Ordinal.{u}) (n : ℕ) :
    #((ordinalStages α).layer a n) < #α :=
  stage_succ_layer_small α unbounded a n

end

end KiwiLean.R190.TraceStageInterface

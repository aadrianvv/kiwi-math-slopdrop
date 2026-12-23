import KiwiLean.R412.SearchTapeGateWitness
/-! Restrict a genuine returned record to the stage it actually kept.
This preserves the exact generating run and the exact printed LP point. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Adaptive Adaptive.ExactLP PrivateGrid
theorem ProducedBy.kept_stage {σ α:Type} {m:ℕ} {run:TapeRow m→α→Guarded σ×ℕ}
    {q:ActiveRecord σ m} {st:σ} (live:ProducedBy run q) (h:q.2=some st):
    ProducedBy run (q.1,some st) :=fun z same=>live z (h.trans same)
#print axioms ProducedBy.kept_stage
end KiwiLean.R412.BitWork

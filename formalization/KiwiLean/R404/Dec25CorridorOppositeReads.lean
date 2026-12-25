import KiwiLean.R404.Dec25CorridorCommonRailPanel
/-! Transitions between gates on the SAME rail are not genuine child
queries in the seam program. They may involve two touching patches.
Delete them before any probabilistic continuity argument: all remaining
gate-to-gate reads have a macroscopic separation. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Relation

def oppositeReads {ι:Type*}(side:ι→Bool)(v:Slot ι→Bool): Slot ι→Bool
  | .inl b => v (.inl b)
  | .inr (.inl i) => v (initial i)
  | .inr (.inr (.inl i)) => v (terminal i)
  | .inr (.inr (.inr (i,j))) => (side j == !side i) && v (linkSlot i j)

theorem no_same_rail_queries {ι:Type*}(side:ι→Bool)(v:Slot ι→Bool):
    accepts side (oppositeReads side v) ↔ accepts side v:=by
  have e:hop side (oppositeReads side v)=hop side v:=by
    funext i j
    apply propext
    change (side j= !(side i) ∧ ((side j == !(side i)) && v (linkSlot i j))=true) ↔ _
    by_cases q:side j= !(side i)
    · simp [hop,q]
    simp [hop,q]
  unfold accepts
  rw [e]
  rfl

theorem pruned_rail_panel {ι:Type*}(W:Bool→Set Site)(P Q:Set Site)(active:ι→Prop)
    (V:ι→Set Site)(side:ι→Bool):
    read W P Q (fun i:Subtype active=>V i.val) (fun i=>side i.val) ↔
      accepts side (oppositeReads side (bits W P Q (maskedPatch active V) side)) :=
  (fixed_rail_panel W P Q active V side).trans (no_same_rail_queries ..).symm

#print axioms pruned_rail_panel
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam


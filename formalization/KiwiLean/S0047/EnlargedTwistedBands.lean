import KiwiLean.S0047.EnlargedTwistedBandDef
import KiwiLean.S0047.EnlargedShapeIntervals
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Contraction IntervalPacket Shape

theorem band_join {D l₁ u₁ l₂ u₂:ℕ} (gap:u₁≤l₂) (lo:l₁≤l₂) (hi:u₁≤u₂)
    {α β:YoungDiagram} (L:List (ℕ×ℕ)) (fit:(hAdd α β).colLen 0≤D)
    (x:Within D l₁ u₁ α (inn L)) (y:Within D l₂ u₂ β (wt L)):
    Within D l₁ u₂ (hAdd α β) (out L):=by
  obtain ⟨p,X⟩:=x
  obtain ⟨q,Y⟩:=y
  refine ⟨_,masked_column_induction L (fun i=>i.val) (fun i=>i.val) u₁ ?_ ?_ ?_ ?_ X Y fit⟩
  · intro i h
    exact Nat.lt_of_succ_le h.2
  · intro i h
    exact Nat.le_of_lt_succ (gap.trans_lt h.1)
  · intro i h
    exact ⟨h.1,h.2.trans hi⟩
  · intro i h
    exact ⟨lo.trans_lt h.1,h.2⟩

#print axioms band_join

end
end KiwiLean.S0047.ColumnLR

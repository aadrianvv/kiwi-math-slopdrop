import KiwiLean.S0047.FiniteTripleListSlots
import KiwiLean.S0047.FiniteTriplePackets37

/-! Three upper packets over the height-five rectangle and a staircase. -/
namespace KiwiLean.S0047.FiniteCore.TripleCap
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Finset Twist
set_option maxHeartbeats 1500000


theorem three_tops {h : ℕ} (ge : 8 ≤ h) (le : h ≤ 64) :
    Packet 64 5 h [h,7,6] [h,7,6] := by
  have P := (rectangle (D:=64) (h:=h) (b:=1) (by omega) le).stack
    ((rectangle (D:=64) (h:=7) (b:=1) (by decide) (by decide)).stack
     (rectangle (h:=6) (b:=1) (by decide) (by decide))
      (by decide) (by decide) (by decide)) (by omega) (by omega) (by omega)
  simpa using P

theorem four_tops {h : ℕ} (ge : 8 ≤ h) (le : h ≤ 64) :
    Packet 64 5 h [h,7,6] [h,5,4,4] := by
  have P := (rectangle (D:=64) (h:=h) (b:=1) (by omega) le).stack
    (Degree37.adjacent_three (by decide)) (by omega) (by omega) (by omega)
  simpa using P

theorem five_tops {h : ℕ} (ge : 8 ≤ h) (le : h ≤ 64) :
    Packet 64 5 h [h,7,6] [h,4,3,3,3] := by
  have P := (rectangle (D:=64) (h:=h) (b:=1) (by omega) le).stack
    (adjacent (h:=6) (by decide) (by decide)) (by omega) (by omega) (by omega)
  simpa using P

theorem Middle.transfer {μ : YoungDiagram} {i : Fin 55} {ds l r : List ℕ} {a : ℕ}
    (good : Middle i ds a l) (area : μ.card = i.val+10) (rows : μ.rowLens = r)
    (test : listSlots ds (a::l) r = true) : Both (finiteSource i) μ :=
  transfer_layout good.size good.realize area rows (list_slots_sound test)

#print axioms Middle.transfer

end
end KiwiLean.S0047.FiniteCore.TripleCap

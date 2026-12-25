import KiwiLean.S0047.EnlargedAdaptiveCapacity
import KiwiLean.S0047.EnlargedMarkedReserve
/-! For the exceptional d=3 case, a fourth tall column already
supplies a marked band using raw columns three, four, and two.
The first two columns may still pay their full 3+2 reserve. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare

theorem fourth_room {a b c z:ℕ} (l:List ℕ) (B:8≤b) (C:8≤c) (Z:8≤z):
    5≤bandCapacity (columnShape ((a-3)::(b-2)::c::z::l)) 3 3:=by
  have rotate:(((a-3)::(b-2)::c::z::l):List ℕ).Perm (c::z::(a-3)::(b-2)::l):=by
    exact (List.perm_append_comm (l₁:=[a-3,b-2]) (l₂:=[c,z])).append_right l
  have swap:((c::z::(a-3)::(b-2)::l):List ℕ).Perm (c::z::(b-2)::(a-3)::l):=
    .cons _ (.cons _ (List.Perm.swap _ _ _))
  rw [perm_shape (rotate.trans swap)]
  apply (show 5≤roomAt 3 ((c::z::(b-2)::(a-3)::l).take 3) from ?_).trans (prefix_room_at ..)
  simp only [List.take_succ_cons,List.take_zero,roomAt,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,pairAt]
  omega

#print axioms fourth_room
end
end KiwiLean.S0047.Marked

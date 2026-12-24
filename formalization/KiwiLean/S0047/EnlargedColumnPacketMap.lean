import KiwiLean.S0047.EnlargedColumnLR
import KiwiLean.S0047.EnlargedLRIntertwiner
/-! An arbitrary two-colour allocation in the actual columns induces a nonzero
map on complex polytabloid spaces restricted to the disjoint symmetric groups. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl TauCeti Equiv Equiv.Perm Finset CriticalHook
open scoped TensorProduct Classical
lemma allocated_count {k r:ℕ} (a : Nat.Partition k) (b : Nat.Partition r) (z : Nat.Partition (k+r))
    (L:List (ℕ×ℕ)) (A:YoungDiagram.ofPartition a=inn L)
    (B:YoungDiagram.ofPartition b=wt L) (Z:YoungDiagram.ofPartition z=out L):
    0<lrCount a b z := by
  unfold lrCount
  rw [A,B,Z]
  exact Nat.card_pos_iff.mpr ⟨column_lr L,inferInstance⟩

theorem allocated_packet_map {k r:ℕ} (a : Nat.Partition k) (b : Nat.Partition r) (z : Nat.Partition (k+r))
    (L:List (ℕ×ℕ)) (A:YoungDiagram.ofPartition a=inn L)
    (B:YoungDiagram.ofPartition b=wt L) (Z:YoungDiagram.ofPartition z=out L):
    ∃F : Representation.IntertwiningMap (sourceBlock z) (packetProduct a b),F≠0 :=
  true_packet_map _ _ _ (allocated_count a b z L A B Z)

theorem column_packet {L:List (ℕ×ℕ)} :
    let a:=(inn L).toPartition rfl
    let b:=(wt L).toPartition rfl
    let z:=(out L).toPartition (Classical.choice (column_lr L)).card_eq
    ∃F:Representation.IntertwiningMap (sourceBlock z) (packetProduct a b),F≠0 := by
  exact allocated_packet_map _ _ _ L (YoungDiagram.ofPartition_toPartition _) (YoungDiagram.ofPartition_toPartition _) (YoungDiagram.ofPartition_toPartition _)
#print axioms column_packet
end
end KiwiLean.S0047.ColumnLR

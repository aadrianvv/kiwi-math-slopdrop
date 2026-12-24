import KiwiLean.S0047.EnlargedLRMultiplicity
import KiwiLean.S0047.EnlargedWordBlockDimension
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl TauCeti Equiv Equiv.Perm Finset CriticalHook
open scoped TensorProduct Classical
theorem true_packet_dimension {k r:ℕ} (a:Nat.Partition k) (b:Nat.Partition r) (z:Nat.Partition (k+r)) :
    Module.finrank ℂ (Representation.IntertwiningMap (sourceBlock z) (packetProduct a b))=lrCount a b z:=by
  exact word_block_dimension a b z _ (block_multiplicity a b z)

theorem true_packet_map {k r:ℕ} (a:Nat.Partition k) (b:Nat.Partition r) (z:Nat.Partition (k+r))
    (h:0<lrCount a b z) : ∃F : Representation.IntertwiningMap (sourceBlock z) (packetProduct a b),F≠0:=by
  have H : 0 < Module.finrank ℂ (Representation.IntertwiningMap (sourceBlock z) (packetProduct a b)) :=
    (true_packet_dimension a b z).symm ▸ h
  let : Nontrivial (Representation.IntertwiningMap (sourceBlock z) (packetProduct a b)) :=
    Module.nontrivial_of_finrank_pos H
  exact exists_ne 0
#print axioms true_packet_dimension
#print axioms true_packet_map
end
end KiwiLean.S0047.ColumnLR

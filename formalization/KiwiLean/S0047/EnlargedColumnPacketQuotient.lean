import KiwiLean.S0047.EnlargedColumnPacketMap
import KiwiLean.S0047.EnlargedPacketIrreducible
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl Equiv Equiv.Perm Representation
open scoped TensorProduct Classical
/-- Surjectivity onto the *whole* local two-colour tensor, not just a
composition factor or a formal positive LR integer. -/
theorem allocated_quotient {k r:ℕ} (a : Nat.Partition k) (b : Nat.Partition r) (z : Nat.Partition (k+r))
    (L:List (ℕ×ℕ)) (A:YoungDiagram.ofPartition a=inn L)
    (B:YoungDiagram.ofPartition b=wt L) (Z:YoungDiagram.ofPartition z=out L):
    ∃F : IntertwiningMap (sourceBlock z) (packetProduct a b),Function.Surjective F :=by
  let : AddCommGroup (Specht (partitionTableau a) ⊗[ℂ] Specht (partitionTableau b)) :=
    Module.addCommMonoidToAddCommGroup ℂ
  let : (spechtRep (partitionTableau a)).IsIrreducible := specht_irreducible _
  let : (spechtRep (partitionTableau b)).IsIrreducible := specht_irreducible _
  let : (packetProduct a b).IsIrreducible := external_irreducible
    (V:=Specht (partitionTableau a)) (W:=Specht (partitionTableau b)) (spechtRep (partitionTableau a)) (spechtRep (partitionTableau b))
  obtain ⟨F,H⟩:=allocated_packet_map a b z L A B Z
  exact ⟨F,onto_irreducible F H⟩
#print axioms allocated_quotient
end
end KiwiLean.S0047.ColumnLR

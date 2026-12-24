import KiwiLean.S0047.EnlargedWordBlockModel
import KiwiLean.S0047.SpechtRowCharacter
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl TauCeti Equiv Equiv.Perm Finset
open scoped TensorProduct Classical
theorem word_block_dimension {k r:ℕ} (a:Nat.Partition k) (b:Nat.Partition r) (z:Nat.Partition (k+r)) (c:ℕ)
    (Hmult:(∑g:Perm (Fin k),∑h:Perm (Fin r),spechtChar a g*spechtChar b h*spechtChar z (finSumPerm g h))=k.factorial*r.factorial*(c:ℤ)) :
    Module.finrank ℂ (Representation.IntertwiningMap (sourceBlock z) (packetProduct a b))=c:=by
  apply dimension_of_weight
  have V {n:ℕ} (p:Nat.Partition n) (u:Perm (Fin n)) : wordChar p u=(spechtChar p u:ℂ) :=
    (spechtChar_eq_word_character p (partitionTableau p) u).symm
  simp only [V]
  exact_mod_cast Hmult
#print axioms word_block_dimension
end
end KiwiLean.S0047.ColumnLR

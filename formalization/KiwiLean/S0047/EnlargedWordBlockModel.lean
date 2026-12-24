import OAI.RepresentationTheory.Saxl.SpechtClassification
import TauCeti.GroupTheory.Perm.SumCongr
import Mathlib.RepresentationTheory.Character
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl Equiv Equiv.Perm Finset
open scoped TensorProduct Classical
def sourceBlock {k r:ℕ} (z:Nat.Partition (k+r)) :
    Representation ℂ (Perm (Fin k) × Perm (Fin r)) (Specht (partitionTableau z)) :=
  (spechtRep (partitionTableau z)).comp (finSumPermHom k r)

def packetProduct {k r:ℕ} (a:Nat.Partition k) (b:Nat.Partition r) :
    Representation ℂ (Perm (Fin k) × Perm (Fin r)) (Specht (partitionTableau a) ⊗[ℂ] Specht (partitionTableau b)) :=
  Representation.tprod ((spechtRep (partitionTableau a)).comp (MonoidHom.fst _ (Perm (Fin r))))
    ((spechtRep (partitionTableau b)).comp (MonoidHom.snd (Perm (Fin k)) _))
def wordChar {n:ℕ} (a:Nat.Partition n) := (spechtRep (partitionTableau a)).character
lemma product_char {k r:ℕ} (a:Nat.Partition k) (b:Nat.Partition r) (g:Perm (Fin k)) (h:Perm (Fin r)) :
    (Representation.character (V:=Specht (partitionTableau a) ⊗[ℂ] Specht (partitionTableau b)) (packetProduct a b)) (g,h)=wordChar a g*wordChar b h:=by
  rw [packetProduct,Representation.char_tensor,Pi.mul_apply]
  rfl
lemma block_char_inv {k r:ℕ} (z:Nat.Partition (k+r)) (g:Perm (Fin k)) (h:Perm (Fin r)) :
    (sourceBlock z).character (g,h)⁻¹=wordChar z (finSumPerm g h):=by
  change (spechtRep (partitionTableau z)).character (finSumPermHom k r (g,h)⁻¹)=_
  rw [map_inv]
  let u:=finSumPermHom k r (g,h);let ρ:=spechtRep (partitionTableau z)
  have e:IsConj u⁻¹ u:=Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv u)
  obtain ⟨s,hs⟩:=isConj_iff.mp e
  have E:=ρ.char_conj u⁻¹ s
  rw [hs] at E
  exact E.symm
theorem dimension_of_weight {k r:ℕ} (a:Nat.Partition k) (b:Nat.Partition r) (z:Nat.Partition (k+r)) (c:ℕ)
    (Hmult:(∑g:Perm (Fin k),∑h:Perm (Fin r),wordChar a g*wordChar b h*wordChar z (finSumPerm g h))=
      (k.factorial:ℂ)*r.factorial*c) :
    Module.finrank ℂ (Representation.IntertwiningMap (sourceBlock z) (packetProduct a b))=c:=by
  let G:=Perm (Fin k) × Perm (Fin r)
  let : Invertible (Nat.card G:ℂ):=invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have H := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (W:=Specht (partitionTableau a) ⊗[ℂ] Specht (partitionTableau b)) (sourceBlock z) (packetProduct a b)
  have C: (Nat.card G:ℂ)=(k.factorial:ℂ)*(r.factorial:ℂ):=by simp [G,Fintype.card_perm]
  have F:(∑u:G,(Representation.character (V:=Specht (partitionTableau a) ⊗[ℂ] Specht (partitionTableau b)) (packetProduct a b)) u*(sourceBlock z).character u⁻¹)=(k.factorial:ℂ)*r.factorial*c:=by
    rw [Fintype.sum_prod_type,←Hmult]
    apply Finset.sum_congr rfl;intro g _
    apply Finset.sum_congr rfl;intro h _
    exact congrArg₂ (·*·) (product_char a b g h) (block_char_inv z g h)
  change (Nat.card G:ℂ)⁻¹*(∑u:G, (Representation.character (V:=Specht (partitionTableau a) ⊗[ℂ] Specht (partitionTableau b)) (packetProduct a b)) u*(sourceBlock z).character u⁻¹)=_ at H
  rw [F,←C,←mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),one_mul] at H
  exact_mod_cast H.symm
#print axioms dimension_of_weight
end
end KiwiLean.S0047.ColumnLR

import KiwiLean.S0047.CriticalHookLRBlock
import KiwiLean.S0047.CriticalHookOrdinaryLayer
import KiwiLean.S0047.SpechtRowCharacter
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis
import KiwiLean.S0047.CriticalHookLRBound

/-! LR coordinates of the *plain* restriction of the literal staircase
polytabloid, including removal levels zero or full degree. The bound by the
degree of the right-hand Specht is established by its lattice recording word. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl TauCeti Equiv Equiv.Perm Finset
open YoungDiagram (ofPartition)
noncomputable section
open scoped Classical

def lrWeight {m r:ℕ} (a:Level m r) (b:Nat.Partition r) : ℕ :=
  Nat.card (LRTableau a.val (staircase m) (ofPartition b))

lemma true_specht_dim_standard {r:ℕ} (b:Nat.Partition r) : spechtDim b=standardCount (ofPartition b) := by
  have t:=spechtChar_eq_word_character b (partitionTableau b) 1
  rw [spechtChar_one,finrank_spechtModule,Representation.char_one] at t
  exact_mod_cast t.symm

theorem lrWeight_le {m r:ℕ} (a:Level m r) (b:Nat.Partition r) : lrWeight a b≤spechtDim b := by
  rw [true_specht_dim_standard]
  exact lr_count_le_standard _ _ _

lemma lr_cast_blocks {k r n:ℕ} (h:k+r=n) (p:Nat.Partition n) (u:PermN k) (v:PermN r) :
  spechtChar p ((finCongr h).permCongr (finSumPerm u v))=
    ∑a:Nat.Partition k,∑b:Nat.Partition r,spechtChar a u*spechtChar b v*(lrCount a b p:ℤ) := by
  subst n;simpa using block_character_lr p u v

lemma char_of_diagram {n:ℕ} {Y:YoungDiagram} (h:Y.card=n) (t:Tableau n Y) (g:PermN n) :
    (spechtChar (Y.toPartition h) g:ℂ)=(spechtRep t).character g := by
  let p:=Y.toPartition h
  have aux (Z:YoungDiagram) (e:ofPartition p=Z) (s:Tableau n Z):
      (spechtChar p g:ℂ)=(spechtRep s).character g :=by subst Z;exact spechtChar_eq_word_character p s g
  exact aux Y (YoungDiagram.ofPartition_toPartition h) t

def levelLeft (m r:ℕ) (h:r≤(staircase m).card) : Level m r ≃
    {a:Nat.Partition ((staircase m).card-r) // ofPartition a ≤ staircase m} where
  toFun a:=⟨a.val.toPartition (child_card a),by rw [YoungDiagram.ofPartition_toPartition];exact a.property.1⟩
  invFun a:=⟨ofPartition a.val,a.property,by
    rw [deleted,Finset.card_sdiff_of_subset a.property]
    change (staircase m).card-(ofPartition a.val).card=r
    rw [YoungDiagram.card_ofPartition];omega⟩
  left_inv a:=Subtype.ext (YoungDiagram.ofPartition_toPartition (child_card a))
  right_inv a:=by
    apply Subtype.ext
    change (ofPartition a.val).toPartition (YoungDiagram.card_ofPartition a.val)=a.val
    exact YoungDiagram.toPartition_ofPartition

theorem literal_lr_restriction (m r:ℕ) (hr:r≤(staircase m).card) (u:PermN ((staircase m).card-r)×PermN r) :
    (restrictedStair m r hr).character u=∑a:Level m r,∑b:Nat.Partition r,
       (lrWeight a b:ℂ)*(spechtRep (leftTableau a)).character u.1*(spechtRep (partitionTableau b)).character u.2 := by
  let p:Nat.Partition (staircase m).card:=(staircase m).toPartition rfl
  let term (a:Nat.Partition ((staircase m).card-r)) (b:Nat.Partition r) :=
    (spechtChar a u.1:ℂ)*(spechtChar b u.2:ℂ)*(lrCount a b p:ℂ)
  have blk : block hr u=(finCongr (Nat.sub_add_cancel hr)).permCongr (finSumPerm u.1 u.2) := rfl
  have main := congrArg (Int.castRingHom ℂ) (lr_cast_blocks (Nat.sub_add_cancel hr) p u.1 u.2)
  change (spechtRep (stairTableau m)).character (block hr u)=_
  rw [←char_of_diagram rfl]
  calc
    _ = ∑a:Nat.Partition ((staircase m).card-r),∑b:Nat.Partition r,term a b := by
      rw [blk]
      simpa only [map_sum,map_mul,map_natCast,Int.coe_castRingHom,Int.cast_natCast,term,p] using main
    _ = ∑a:{a:Nat.Partition ((staircase m).card-r) // ofPartition a ≤ staircase m},∑b:Nat.Partition r,term a.val b := by
      rw [←Fintype.sum_subtype_add_sum_subtype (fun a:Nat.Partition ((staircase m).card-r)=>ofPartition a≤staircase m)]
      apply add_eq_left.mpr;apply Finset.sum_eq_zero;intro a _;apply Finset.sum_eq_zero;intro b _
      have ne:¬ofPartition a.val≤ofPartition p:=by
        rw [show ofPartition p=staircase m from YoungDiagram.ofPartition_toPartition rfl];exact a.property
      let _:IsEmpty (LRTableau (ofPartition a.val) (ofPartition p) (ofPartition b)):=isEmpty_lrTableau_of_not_le ne
      simp [term,lrCount,Nat.card_of_isEmpty]
    _ = _ := by
      rw [←Equiv.sum_comp (levelLeft m r hr) (fun a=>∑b:Nat.Partition r,term a.val b)]
      apply Finset.sum_congr rfl;intro a _;apply Finset.sum_congr rfl;intro b _
      have proj : ((levelLeft m r hr) a).val=a.val.toPartition (child_card a) := rfl
      simp only [term,proj]
      change (spechtChar (a.val.toPartition (child_card a)) u.1:ℂ)*(spechtChar b u.2:ℂ)*(lrCount (a.val.toPartition (child_card a)) b p:ℂ)=_
      rw [char_of_diagram _ (leftTableau a),spechtChar_eq_word_character b (partitionTableau b)]
      have e:lrCount (a.val.toPartition (child_card a)) b p=lrWeight a b:=by
        simp [lrCount,lrWeight,p,YoungDiagram.ofPartition_toPartition]
      rw [e]
      exact (mul_comm _ (lrWeight a b:ℂ)).trans (mul_assoc ..).symm

#print axioms literal_lr_restriction
#print axioms lrWeight_le
end
end KiwiLean.S0047.CriticalHook

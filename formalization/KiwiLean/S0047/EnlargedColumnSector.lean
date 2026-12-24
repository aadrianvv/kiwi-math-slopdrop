import KiwiLean.S0047.EnlargedColumnPacketQuotient
import KiwiLean.S0047.EnlargedLocalProduct

/-! A genuinely two-block, coordinate-sector version of the LR induction step.
Given literal projected Specht components in disjoint alphabets, their complete
induced support contains every shape certified by the column splitting, inside
any invariant ambient space containing their pointwise products. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl Equiv Equiv.Perm Representation Allocation
open scoped TensorProduct Classical
variable {k r d:ℕ}
abbrev splitEquiv (k r:ℕ):Fin (k+r) ≃ Fin k ⊕ Fin r:= finSumFinEquiv.symm

theorem fiber_block_factors (g:Perm (Fin (k+r))) (hg:g∈fiberGroup (side (splitEquiv k r))) :
    ∃p:Perm (Fin k) × Perm (Fin r),finSumPerm p.1 p.2=g:=by
  let e:=splitEquiv k r
  let s:sectorGroup (fun i=>(e i).isLeft=true):=⟨g,by
    intro i
    have H:(e (g i)).isLeft=(e i).isLeft:=hg i
    change (e (g i)).isLeft=true ↔ (e i).isLeft=true
    rw [H]⟩
  exact ⟨(leftRestriction e s,rightRestriction e s),sumPerm_restrictions e s⟩

theorem sector_quotient_lift (a:Nat.Partition k) (b:Nat.Partition r) (z:Nat.Partition (k+r))
    (F:IntertwiningMap (sourceBlock z) (packetProduct a b)) (surj:Function.Surjective F)
    (u:IntertwiningMap (spechtRep (partitionTableau a)) (wordRep k d))
    (v:IntertwiningMap (spechtRep (partitionTableau b)) (wordRep r d))
    (hu:u≠0) (hv:v≠0) (q:Fin d→Bool)
    (left:∀x w,u x w≠0→∀i,q (w i)=true) (right:∀y w,v y w≠0→∀i,q (w i)=false)
    (S:Subrepresentation (wordRep (k+r) d))
    (pure:∀ x y,positionProduct (splitEquiv k r) (u x) (v y)∈S):
    ∃f:IntertwiningMap (spechtRep (partitionTableau z)) S.toRepresentation,f≠0 :=by
  let e:=splitEquiv k r
  let J:=joined e u.toLinearMap v.toLinearMap
  let f:=J.comp F.toLinearMap
  apply fiber_image (spechtRep (partitionTableau z)) S (side e) q f
  · intro eq
    have bad : J=0:=by
      apply LinearMap.ext;intro t
      obtain ⟨x,rfl⟩:=surj t
      exact LinearMap.congr_fun eq x
    exact joined_not_zero e u.toLinearMap v.toLinearMap (fun x=>hu (IntertwiningMap.ext x)) (fun x=>hv (IntertwiningMap.ext x)) bad
  · intro g hg x
    obtain ⟨⟨g₁,g₂⟩,rfl⟩:=fiber_block_factors g hg
    have E:=LinearMap.congr_fun (F.isIntertwining' (g₁,g₂)) x
    change F ((spechtRep (partitionTableau z)) (finSumPerm g₁ g₂) x)=TensorProduct.map
      (spechtRep (partitionTableau a) g₁) (spechtRep (partitionTableau b) g₂) (F x) at E
    change J (F ((spechtRep (partitionTableau z)) (finSumPerm g₁ g₂) x))=_
    rw [E]
    exact joined_equivariant e (spechtRep (partitionTableau a)) (spechtRep (partitionTableau b)) u v g₁ g₂ (F x)
  · intro x;exact joined_mem e u.toLinearMap v.toLinearMap S pure (F x)
  · intro x w nx;exact joined_colored e u.toLinearMap v.toLinearMap q left right (F x) w nx

theorem column_sector (a:Nat.Partition k) (b:Nat.Partition r) (z:Nat.Partition (k+r))
    (L:List (ℕ×ℕ)) (A:YoungDiagram.ofPartition a=inn L)
    (B:YoungDiagram.ofPartition b=wt L) (Z:YoungDiagram.ofPartition z=out L)
    (u:IntertwiningMap (spechtRep (partitionTableau a)) (wordRep k d))
    (v:IntertwiningMap (spechtRep (partitionTableau b)) (wordRep r d))
    (hu:u≠0) (hv:v≠0) (q:Fin d→Bool)
    (left:∀x w,u x w≠0→∀i,q (w i)=true) (right:∀y w,v y w≠0→∀i,q (w i)=false)
    (S:Subrepresentation (wordRep (k+r) d))
    (pure:∀ x y,positionProduct (splitEquiv k r) (u x) (v y)∈S):
    ∃f:IntertwiningMap (spechtRep (partitionTableau z)) S.toRepresentation,f≠0 :=by
  obtain ⟨F,H⟩:=allocated_quotient a b z L A B Z
  exact sector_quotient_lift a b z F H u v hu hv q left right S pure
#print axioms column_sector
end
end KiwiLean.S0047.ColumnLR

import KiwiLean.S0047.EnlargedRawMaskedWitness
/-! An actual ordinary projected constituent supplies some true projected
exchange sign. Even commutation of an outside linear mask with the flip is
not required for this statement about *images* of the genuine two sectors. -/
namespace KiwiLean.S0047.IntervalPacket
noncomputable section
open OAI.Saxl KiwiLean.S0047.Contraction Representation Equiv
open scoped TensorProduct

def splitOnto {n:ℕ} {V:Type*} [AddCommGroup V] [Module ℂ V] (ρ:Representation ℂ (Perm (Fin n)) V)
    (p:Bool):IntertwiningMap (ρ.tprod ρ) (signedSquare ρ p).toRepresentation where
  toLinearMap := (LinearMap.id + flipSign ℂ p • (TensorProduct.comm ℂ V V).toLinearMap).codRestrict _
    (by intro x;apply Module.End.mem_eigenspace_iff.mpr;cases p <;>simp [flipSign,add_comm])
  isIntertwining' g := by
    apply LinearMap.ext;intro x;apply Subtype.ext
    change (ρ.tprod ρ) g x+flipSign ℂ p • TensorProduct.comm ℂ V V ((ρ.tprod ρ) g x)
      = (ρ.tprod ρ) g (x+flipSign ℂ p • TensorProduct.comm ℂ V V x)
    rw [map_add,map_smul];congr 2;exact (TensorProduct.map_comm (ρ g) (ρ g) x).symm

def restrictRange {G X Y:Type*} [Group G] [AddCommMonoid X] [Module ℂ X] [AddCommMonoid Y] [Module ℂ Y]
    {ρ:Representation ℂ G X} {σ:Representation ℂ G Y} (P:IntertwiningMap ρ σ):
    IntertwiningMap ρ P.range.toRepresentation where
  toLinearMap:=P.toLinearMap.rangeRestrict
  isIntertwining' g:=by apply LinearMap.ext;intro x;apply Subtype.ext;exact LinearMap.congr_fun (P.isIntertwining' g) x

theorem projected_some_sign {n d:ℕ} {a b:YoungDiagram} (t:Tableau n a) (v:Tableau n b)
    (A:IntertwiningMap (wordRep n (a.colLen 0*a.colLen 0)) (wordRep n d))
    (f:IntertwiningMap (spechtRep v) (A.comp (spechtTensorMap t t)).range.toRepresentation) (nf:f≠0):
    ∃p:Bool,CompressedOccurrence t v p A:=by
  let P:=A.comp (spechtTensorMap t t)
  let R:=restrictRange P
  have sur:Function.Surjective R:=P.toLinearMap.surjective_rangeRestrict
  obtain ⟨i,hi⟩:=KiwiLean.S0047.Allocation.finite_equivariant_section R sur
  let B:=i.comp f
  let G (p:Bool):=(restrictRange (compressedMap t p A)).comp ((splitOnto (spechtRep t) p).comp B)
  by_contra miss
  have kill (p:Bool):G p=0:=by by_contra ne;exact miss ⟨p,G p,ne⟩
  apply nf;apply IntertwiningMap.ext;apply LinearMap.ext;intro x;apply Subtype.ext
  have zero (p:Bool): P (B x+flipSign ℂ p • TensorProduct.comm ℂ _ _ (B x))=0 := by
    exact congrArg Subtype.val (DFunLike.congr_fun (kill p) x)
  have z:P (B x)=0:=by
    funext w
    have eval (p:Bool): P (B x) w + flipSign ℂ p * P (TensorProduct.comm ℂ _ _ (B x)) w=0:=by
      have hh:=zero p
      rw [map_add, map_smul] at hh
      exact congrFun hh w
    have plus:=eval true
    have minus:=eval false
    change P (B x) w + 1*_ = 0 at plus
    change P (B x) w + (-1)*_ = 0 at minus
    change P (B x) w = 0
    linear_combination (plus + minus)/2
  exact (congrArg Subtype.val (hi (f x))).symm.trans z
#print axioms projected_some_sign
end
end KiwiLean.S0047.IntervalPacket


import KiwiLean.S0047.SignTransfer

/-! The sign twist is applied to just one tensor factor. It therefore
transposes the target, but does not commute with the physical flip.
An explicitly separating coefficient after that twist, not ordinary
multiplicity alone, supplies both signs on the transposed target. -/
namespace KiwiLean.S0047
open OAI.Saxl
open scoped TensorProduct
noncomputable section

private def twistedSubEq {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Equiv.Perm (Fin n)) V} {S T : Subrepresentation ρ} (h : S=T) :
    (signTwist S.toRepresentation).Equiv (signTwist T.toRepresentation) := by
  subst T;exact .refl _

private def twistedShapeEq {n : ℕ} {α β : YoungDiagram} (h : α=β)
    (a : Tableau n α) (b : Tableau n β) :
    (signTwist (spechtRep a)).Equiv (signTwist (spechtRep b)) := by
  subst β;exact twistedSubEq (spechtSub_tableau_independent a b)

def actualSignTwist {n : ℕ} {α : YoungDiagram} (self : α.transpose=α) (a : Tableau n α) :
    (spechtRep a).Equiv (signTwist (spechtRep a)) :=
  (Classical.choice (specht_sign_transpose a)).trans (twistedShapeEq self (transposeTableau a) a)

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ (Equiv.Perm (Fin n)) V)
def leftSignTwist (J : ρ.Equiv (signTwist ρ)) :=
  TensorProduct.congr J.toLinearEquiv (LinearEquiv.refl ℂ V)

lemma leftSignTwist_act (J : ρ.Equiv (signTwist ρ)) (g : Equiv.Perm (Fin n)) (x : V⊗[ℂ]V) :
    leftSignTwist ρ J ((ρ.tprod ρ) g x)=signC g • (ρ.tprod ρ) g (leftSignTwist ρ J x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    have H:=LinearMap.congr_fun (J.toIntertwiningMap.isIntertwining' g) x
    change J (ρ g x)=signC g • ρ g (J x) at H
    change J (ρ g x) ⊗ₜ[ℂ] ρ g y = signC g • (ρ g (J x) ⊗ₜ[ℂ] ρ g y)
    rw [H,TensorProduct.smul_tmul']
  | add x y ih jh => rw [map_add,map_add,ih,jh,map_add,map_add,smul_add]

private def sectorProject (p : Bool) : Representation.IntertwiningMap (ρ.tprod ρ)
    (signedSquare ρ p).toRepresentation where
  toLinearMap := (LinearMap.id + flipSign ℂ p • (TensorProduct.comm ℂ V V).toLinearMap).codRestrict _
    (by intro x;apply Module.End.mem_eigenspace_iff.mpr;cases p <;>simp [flipSign,add_comm])
  isIntertwining' g := by
    apply LinearMap.ext;intro x;apply Subtype.ext
    change (ρ.tprod ρ) g x+flipSign ℂ p • TensorProduct.comm ℂ V V ((ρ.tprod ρ) g x)
      = (ρ.tprod ρ) g (x+flipSign ℂ p • TensorProduct.comm ℂ V V x)
    rw [map_add,map_smul];congr 2;exact (TensorProduct.map_comm (ρ g) (ρ g) x).symm

def twistTarget {ν : YoungDiagram} (t : Tableau n ν)
    (f : Representation.IntertwiningMap (spechtRep t) (ρ.tprod ρ)) (J : ρ.Equiv (signTwist ρ))
    (E : (spechtRep t).Equiv (signTwist (spechtRep (transposeTableau t)))) :
    Representation.IntertwiningMap (spechtRep (transposeTableau t)) (ρ.tprod ρ) where
  toLinearMap := (leftSignTwist ρ J).toLinearMap.comp (f.toLinearMap.comp E.symm.toLinearEquiv.toLinearMap)
  isIntertwining' g :=by
    apply LinearMap.ext;intro x
    have H : E.symm (spechtRep (transposeTableau t) g x)=signC g • spechtRep t g (E.symm x):=by
      apply E.injective
      change E (E.symm (spechtRep (transposeTableau t) g x)) = E (signC g • spechtRep t g (E.symm x))
      rw [E.apply_symm_apply,map_smul]
      have h:=LinearMap.congr_fun (E.toIntertwiningMap.isIntertwining' g) (E.symm x)
      change E (spechtRep t g (E.symm x))=signC g • spechtRep (transposeTableau t) g (E (E.symm x)) at h
      rw [h,E.apply_symm_apply,smul_smul,signC_mul_self,one_smul]
    change leftSignTwist ρ J (f (E.symm (spechtRep (transposeTableau t) g x)))
        =(ρ.tprod ρ) g (leftSignTwist ρ J (f (E.symm x)))
    rw [H,map_smul,f.isIntertwining,map_smul,leftSignTwist_act,smul_smul,signC_mul_self,one_smul]

/-- A single genuine coefficient separating the twisted image vector from
its flip suffices to realize both signs of the *opposite* Young diagram. -/
theorem transposed_both_of_separated {n : ℕ} {α ν : YoungDiagram} (a : Tableau n α)
    (t : Tableau n ν) (J : (spechtRep a).Equiv (signTwist (spechtRep a)))
    (f : Representation.IntertwiningMap (spechtRep t) ((spechtRep a).tprod (spechtRep a)))
    (x : Specht t) (L : Module.Dual ℂ (Specht a ⊗[ℂ] Specht a))
    (pos : L (leftSignTwist (spechtRep a) J (f x)) ≠ 0)
    (zero : L (TensorProduct.comm ℂ _ _ (leftSignTwist (spechtRep a) J (f x)))=0) :
    ∀ p : Bool, 0<signedMultiplicity a (transposeTableau t) p := by
  let E:=Classical.choice (specht_sign_transpose t)
  let G:=twistTarget (spechtRep a) t f J E
  let y:=E x
  have H : G y=leftSignTwist (spechtRep a) J (f x) := by
    change leftSignTwist _ J (f (E.symm (E x)))=_
    rw [E.symm_apply_apply]
  intro p
  apply (signedMultiplicity_pos_iff a _ p).mpr
  refine ⟨(sectorProject (spechtRep a) p).comp G,?_⟩
  intro h;apply pos
  have hx:=congrArg (fun z=>(L z.val)) (DFunLike.congr_fun h y)
  change L (G y+flipSign ℂ p • TensorProduct.comm ℂ _ _ (G y))=L 0 at hx
  simpa only [H,map_add,map_smul,zero,smul_zero,add_zero,map_zero] using hx

#print axioms actualSignTwist
#print axioms transposed_both_of_separated
end
end KiwiLean.S0047

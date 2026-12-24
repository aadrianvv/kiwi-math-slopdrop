import KiwiLean.S0047.EnlargedPacketOrbit
import OAI.RepresentationTheory.Saxl.CyclicSector

/-! Semisimplicity is used constructively at the level of the proof:
average a linear right inverse over the finite group, then normalize by
its true order. Thus an occurrence solely in a *projected* packet image,
rather than an assumed lift into the original Specht square, suffices. -/
namespace KiwiLean.S0047.Allocation
noncomputable section
open OAI.Saxl

universe uG uX uY

lemma finite_equivariant_section {G:Type uG} {X:Type uX} {Y:Type uY} [Group G] [Fintype G]
    [AddCommMonoid X] [Module ℂ X] [AddCommMonoid Y] [Module ℂ Y]
    {ρ:Representation ℂ G X} {σ:Representation ℂ G Y} (P:Representation.IntertwiningMap ρ σ)
    (surj:Function.Surjective P) :
    ∃A:Representation.IntertwiningMap σ ρ,∀y,P (A y)=y:=by
  classical
  let := Module.addCommMonoidToAddCommGroup ℂ (M:=X)
  let := Module.addCommMonoidToAddCommGroup ℂ (M:=Y)
  obtain ⟨s,hs⟩:=P.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  have right (y:Y):P (s y)=y:=LinearMap.congr_fun hs y
  let c:ℂ:=(Fintype.card G:ℂ)⁻¹
  refine ⟨c • averagedMap σ ρ s,?_⟩
  intro y
  change P (c • averagedMap σ ρ s y)=y
  rw [map_smul,averagedMap_apply,map_sum]
  have term (g:G):P (ρ g (s (σ g⁻¹ y)))=y:=by
    rw [show P (ρ g (s (σ g⁻¹ y)))=σ g (P (s (σ g⁻¹ y))) from LinearMap.congr_fun (P.isIntertwining' g) _,
      right,←Module.End.mul_apply,←map_mul,mul_inv_cancel,map_one];rfl
  simp only [term,Finset.sum_const,Finset.card_univ]
  rw [←Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card G:ℂ)≠0),one_smul]

theorem transposed_of_packet_image {n k h:ℕ} {α β:YoungDiagram} (a:Tableau n α) (self:α.transpose=α)
    (t:Tableau n β) {W:Type*} [AddCommGroup W] [Module ℂ W]
    {τ:Representation ℂ (Permut n) W} (P:Representation.IntertwiningMap (selectedRep a k h).toRepresentation τ)
    (f:Representation.IntertwiningMap (spechtRep t) P.range.toRepresentation) (nf:f≠0) :
    ∀p:Bool,0<signedMultiplicity a (transposeTableau t) p:=by
  classical
  let R:Representation.IntertwiningMap (selectedRep a k h).toRepresentation P.range.toRepresentation:={
    toLinearMap:=P.toLinearMap.rangeRestrict
    isIntertwining' g:=by apply LinearMap.ext;intro x;apply Subtype.ext;exact LinearMap.congr_fun (P.isIntertwining' g) x }
  have surj:Function.Surjective R:=by
    intro y;obtain ⟨z,eq⟩:=y.property;exact ⟨z,Subtype.ext eq⟩
  have inv: ∃A:Representation.IntertwiningMap P.range.toRepresentation (selectedRep a k h).toRepresentation, ∀y,R (A y)=y := by
    exact @finite_equivariant_section (Permut n) (↥(selectedRep a k h).toSubmodule) (↥P.range.toSubmodule) _ _ _ _ _ _ (selectedRep a k h).toRepresentation P.range.toRepresentation R surj
  obtain ⟨A,rightInv⟩:=inv
  obtain ⟨x,nx⟩:∃x,f x≠0:=by
    by_contra! no;apply nf;apply Representation.IntertwiningMap.ext;apply LinearMap.ext;exact no
  let inc:Representation.IntertwiningMap (selectedRep a k h).toRepresentation (sqRep a):={
    toLinearMap := (selectedRep a k h).toSubmodule.subtype
    isIntertwining' _ := rfl }
  let lift:Representation.IntertwiningMap (spechtRep t) (sqRep a):=inc.comp (A.comp f)
  apply transposed_both_of_packets a self k h t lift x
  · intro eq;apply nx
    have H:A (f x)=0:=Subtype.ext eq
    rw [←rightInv (f x),H,map_zero]
  · exact (A (f x)).property

#print axioms finite_equivariant_section
#print axioms transposed_of_packet_image
end
end KiwiLean.S0047.Allocation

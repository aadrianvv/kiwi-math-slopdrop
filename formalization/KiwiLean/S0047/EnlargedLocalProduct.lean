import KiwiLean.S0047.EnlargedSectorInduction
import OAI.RepresentationTheory.Saxl.PositionTensor

/-! Binary composition in the true coordinate word representation. Each local
factor keeps its own alphabet; all assertions use literal coordinates and the
permutation of the actual assigned label sets. -/
namespace KiwiLean.S0047.Allocation
noncomputable section
open OAI.Saxl Equiv
open scoped TensorProduct Classical
variable {n k r d:ℕ} (e:Fin n ≃ Fin k ⊕ Fin r)
variable {X Y:Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

def joined (u:X→ₗ[ℂ]WordSpace k d) (v:Y→ₗ[ℂ]WordSpace r d):X⊗[ℂ]Y→ₗ[ℂ]WordSpace n d :=
  (positionTensor e).toLinearMap.comp (TensorProduct.map u v)

@[simp] lemma joined_pure (u:X→ₗ[ℂ]WordSpace k d) (v:Y→ₗ[ℂ]WordSpace r d) (x:X) (y:Y):
   joined e u v (x⊗ₜ[ℂ]y)=positionProduct e (u x) (v y):=by simp [joined]

theorem joined_not_zero (u:X→ₗ[ℂ]WordSpace k d) (v:Y→ₗ[ℂ]WordSpace r d)
    (hu:u≠0) (hv:v≠0):joined e u v≠0:=by
  obtain ⟨x,w,l⟩:∃ x w,u x w≠0:=by
    by_contra! h;apply hu;ext x w;exact h x w
  obtain ⟨y,z,t⟩:∃ y z,v y z≠0:=by
    by_contra! h;apply hv;ext y z;exact h y z
  intro zero
  have E:=congrArg (fun (F:X⊗[ℂ]Y→ₗ[ℂ]WordSpace n d)=>F (x⊗ₜ[ℂ]y) (joinPositions e w z)) zero
  rw [joined_pure] at E
  simp only [positionProduct,leftWord_join,rightWord_join,LinearMap.zero_apply,Pi.zero_apply,mul_ne_zero l t] at E

theorem joined_mem (u:X→ₗ[ℂ]WordSpace k d) (v:Y→ₗ[ℂ]WordSpace r d) (S:Subrepresentation (wordRep n d))
    (pure:∀ x y,positionProduct e (u x) (v y)∈S) (z:X⊗[ℂ]Y): joined e u v z∈S:=by
  induction z using TensorProduct.inductionOn with
  | tmul x y=>rw [joined_pure];exact pure x y
  | add z t ih jh=>rw [map_add];exact S.toSubmodule.add_mem ih jh

theorem joined_equivariant (ρ:Representation ℂ (Perm (Fin k)) X) (σ:Representation ℂ (Perm (Fin r)) Y)
    (u:Representation.IntertwiningMap ρ (wordRep k d)) (v:Representation.IntertwiningMap σ (wordRep r d))
    (g:Perm (Fin k)) (h:Perm (Fin r)) (z:X⊗[ℂ]Y):
    joined e u.toLinearMap v.toLinearMap (TensorProduct.map (ρ g) (σ h) z)=
      wordRep n d (sumPerm e g h) (joined e u.toLinearMap v.toLinearMap z):=by
  induction z using TensorProduct.inductionOn with
  | tmul x y=>
    rw [TensorProduct.map_tmul,joined_pure,joined_pure,positionProduct_equivariant]
    exact congrArg₂ (positionProduct e) (LinearMap.congr_fun (u.isIntertwining' g) x) (LinearMap.congr_fun (v.isIntertwining' h) y)
  | add z t ih jh=>simp only [map_add,ih,jh]

def side (i:Fin n) : Bool := (e i).isLeft

theorem joined_colored (u:X→ₗ[ℂ]WordSpace k d) (v:Y→ₗ[ℂ]WordSpace r d) (q:Fin d→Bool)
    (left:∀x w,u x w≠0→∀i,q (w i)=true) (right:∀y w,v y w≠0→∀i,q (w i)=false)
    (z:X⊗[ℂ]Y) (w:Fin n→Fin d) (nz:joined e u v z w≠0):wordColors (side e) q w:=by
  by_contra bad
  apply nz
  clear nz
  induction z using TensorProduct.inductionOn with
  | tmul x y=>
    rw [joined_pure]
    change u x (leftWord e w) * v y (rightWord e w)=0
    by_contra h
    apply bad;intro i
    obtain ⟨j,rfl⟩:=e.symm.surjective i
    cases j with
    | inl j=>simpa only [side,leftWord,e.apply_symm_apply,Sum.isLeft_inl] using left x _ (left_ne_zero_of_mul h) j
    | inr j=>simpa only [side,rightWord,e.apply_symm_apply,Sum.isLeft_inr] using right y _ (right_ne_zero_of_mul h) j
  | add z t ih jh=>
    rw [map_add,Pi.add_apply,ih,jh,add_zero]
#print axioms joined_not_zero
#print axioms joined_equivariant
#print axioms joined_colored
end
end KiwiLean.S0047.Allocation

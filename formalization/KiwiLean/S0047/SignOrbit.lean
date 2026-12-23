import OAI.RepresentationTheory.Saxl.SignEquivalence
import KiwiLean.S0047.FlipCharacter

/-! The sign-isotypic average of a tensor seed can be assigned a physical flip
eigenvalue directly when a relabeling interchanges its two factors. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl
open scoped TensorProduct
variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

def signOrbit (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) (z : V) : V :=
  ∑ g : Equiv.Perm (Fin n), signC g • ρ g z

lemma signOrbit_shift (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) (z : V)
    (h : Equiv.Perm (Fin n)) : signOrbit ρ (ρ h z) = signC h • signOrbit ρ z := by
  classical
  unfold signOrbit
  rw [← (Equiv.sum_comp (Equiv.mulRight h) fun g => signC g • ρ g z), Finset.smul_sum]
  apply Finset.sum_congr rfl; intro g _
  change signC g • ρ g (ρ h z) = signC h • (signC (g*h) • ρ (g*h) z)
  rw [map_mul,map_mul,Module.End.mul_apply,smul_smul,mul_left_comm,signC_mul_self,mul_one]

lemma signOrbit_eigen (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) (z : V)
    (h : Equiv.Perm (Fin n)) : ρ h (signOrbit ρ z) = signC h • signOrbit ρ z := by
  classical
  unfold signOrbit
  rw [map_sum,← (Equiv.sum_comp (Equiv.mulLeft h) fun g => signC g • ρ g z), Finset.smul_sum]
  apply Finset.sum_congr rfl; intro g _
  change ρ h (signC g • ρ g z) = signC h • (signC (h*g) • ρ (h*g) z)
  rw [map_smul,map_mul,map_mul,Module.End.mul_apply,smul_smul,←mul_assoc,signC_mul_self,one_mul]

lemma signOrbit_equivariant {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (Equiv.Perm (Fin n)) V} {σ : Representation ℂ (Equiv.Perm (Fin n)) W}
    (T : Representation.IntertwiningMap ρ σ) (z : V) : T (signOrbit ρ z) = signOrbit σ (T z) := by
  simp only [signOrbit,map_sum,map_smul]
  apply Finset.sum_congr rfl; intro g _
  exact congrArg (signC g • ·) (LinearMap.congr_fun (T.isIntertwining' g) z)

theorem flip_signOrbit (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) (x y : V)
    (w : Equiv.Perm (Fin n)) (hw : ρ w x = y) (hw' : ρ w y = x) :
    TensorProduct.comm ℂ _ _ (signOrbit (ρ.tprod ρ) (x ⊗ₜ[ℂ] y)) =
      signC w • signOrbit (ρ.tprod ρ) (x ⊗ₜ[ℂ] y) := by
  calc
    _ = signOrbit (ρ.tprod ρ) (y ⊗ₜ[ℂ] x) := by simp [signOrbit]
    _ = signOrbit (ρ.tprod ρ) ((ρ.tprod ρ) w (x ⊗ₜ[ℂ] y)) := by rw [Representation.tprod_apply,TensorProduct.map_tmul,hw,hw']
    _ = _ := signOrbit_shift _ _ w

def transposeLabels {μ : YoungDiagram} (hμ : μ.transpose = μ) (t : Tableau n μ) : Equiv.Perm (Fin n) :=
  let e : Equiv.Perm μ.cells := {
    toFun := fun x => ⟨x.val.swap,by have h : x.val.swap ∈ μ.transpose := YoungDiagram.mem_transpose.mpr x.property; rwa [hμ] at h⟩
    invFun := fun x => ⟨x.val.swap,by have h : x.val.swap ∈ μ.transpose := YoungDiagram.mem_transpose.mpr x.property; rwa [hμ] at h⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  (t.trans e).trans t.symm

lemma transposeLabels_apply {μ : YoungDiagram} (hμ : μ.transpose = μ) (t : Tableau n μ) (x : Fin n) :
    (t (transposeLabels hμ t x)).val = (t x).val.swap := by
  simp only [transposeLabels,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

lemma transposeLabels_involutive {μ : YoungDiagram} (hμ : μ.transpose = μ) (t : Tableau n μ) :
    Function.Involutive (transposeLabels hμ t) := by
  intro i; apply t.injective; apply Subtype.ext; rw [transposeLabels_apply,transposeLabels_apply]; rfl

#print axioms flip_signOrbit
end
end KiwiLean.S0047

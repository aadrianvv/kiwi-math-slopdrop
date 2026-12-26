import KiwiLean.S0047.EnlargedTwistedDetection
import TauCeti.RepresentationTheory.Irreducible
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Construction of an actual normalized sign intertwiner on the prescribed
self-conjugate complex Specht space. Its square is literally the identity;
no orthonormal basis or unitarization is assumed. -/
namespace KiwiLean.S0047.Assoc
open OAI.Saxl
noncomputable section

structure SignedInvolution {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) where
  op : V →ₗ[ℂ] V
  square : ∀v,op (op v)=v
  signed : ∀g v,op (ρ g v)=signC g • ρ g (op v)

theorem normalize {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) [ρ.IsIrreducible]
    (j : V≃ₗ[ℂ]V) (cross : ∀ g v,j (ρ g v)=signC g • ρ g (j v)) :
    Nonempty (SignedInvolution ρ) := by
  have sq (g) (v) : (j.trans j) (ρ g v)=ρ g ((j.trans j) v) := by
    change j (j (ρ g v))=ρ g (j (j v))
    rw [cross,map_smul,cross,smul_smul,signC_mul_self,one_smul]
  obtain ⟨c,h⟩:=Representation.IsIrreducible.exists_unit_smul_of_intertwines
    (ρ:=ρ) (σ:=ρ) (j.trans j) (LinearEquiv.refl ℂ V) sq (fun _ _ => rfl)
  obtain ⟨s,S⟩:=IsAlgClosed.exists_pow_nat_eq ((c : ℂ)⁻¹) (n:=2) (by decide)
  have ss : (s*s)*(c:ℂ)=1 := by rw [←pow_two,S,inv_mul_cancel₀ c.ne_zero]
  refine ⟨⟨s • j.toLinearMap,?_,?_⟩⟩
  · intro v
    change s • j (s • j v)=v
    have H : j (j v)=(c:ℂ) • v := h v
    rw [map_smul,H,smul_smul,smul_smul,ss,one_smul]
  · intro g v
    change s • j (ρ g v)=signC g • ρ g (s • j v)
    rw [cross,map_smul,smul_comm s]

theorem actual_self_associator {n : ℕ} {α : YoungDiagram} (a : Tableau n α)
    (sc : α.transpose=α) : Nonempty (SignedInvolution (spechtRep a)) := by
  let _ := specht_irreducible a
  let j:=actualSignTwist sc a
  apply normalize (spechtRep a) j.toLinearEquiv
  intro g v
  exact LinearMap.congr_fun (j.toIntertwiningMap.isIntertwining' g) v

#print axioms actual_self_associator
end
end KiwiLean.S0047.Assoc

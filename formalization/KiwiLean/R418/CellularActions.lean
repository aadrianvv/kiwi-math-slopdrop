import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Basic

/-! The structural operations of the cited oligomorphic-group classification,
in literal permutation-action language. The supergroup constructor here
is stronger than the closed-supergroup version: an orbit upper bound
requires only subgroup inclusion, not topological closedness. -/
namespace KiwiLean.R418
universe u
variable {α β κ : Type*}

/-- The actual permutation realized on the disjoint-union domain when
`G` acts on each individual copy's underlying points. -/
def wreathDomainPermutation {α : Type*} (H : Subgroup (Equiv.Perm α)) (σ : Equiv.Perm κ) (moves : κ→H) : Equiv.Perm (κ×α) where
  toFun z := (σ z.1,(moves z.1).val z.2)
  invFun z := (σ.symm z.1,(moves (σ.symm z.1)).val.symm z.2)
  left_inv z := by rcases z with ⟨i,x⟩; simp
  right_inv z := by rcases z with ⟨i,x⟩; simp


/-- Two independently acting labelled sorts, on their actual disjoint union. -/
def cellularSum (H : Subgroup (Equiv.Perm α)) (K : Subgroup (Equiv.Perm β)) :
    Subgroup (Equiv.Perm (α⊕β)) := (H.prod K).map (Equiv.Perm.sumCongrHom α β)

/-- Unrestricted permutational wreath product on its imprimitive action
on countably infinitely many genuine copies of the input domain. -/
def cellularCopies (H : Subgroup (Equiv.Perm α)) : Subgroup (Equiv.Perm (ℕ×α)) where
  carrier := {g | ∃ (s : Equiv.Perm ℕ) (h : ℕ→H), wreathDomainPermutation H s h=g}
  one_mem' := ⟨1,fun _ => 1,Equiv.ext (fun _ => rfl)⟩
  mul_mem' := by
    rintro a b ⟨s,h,rfl⟩ ⟨t,k,rfl⟩
    exact ⟨s*t,fun i => h (t i)*k i,Equiv.ext (fun _ => rfl)⟩
  inv_mem' := by
    rintro a ⟨s,h,rfl⟩
    exact ⟨s⁻¹,fun i => (h (s.symm i))⁻¹,Equiv.ext (fun _ => rfl)⟩

/-- A finite derivation from ordinary permutation groups on finite
domains. This is a safe upper envelope of the authentic *closed*
group structural class, not an asserted characterization of theories. -/
inductive CellularGenerated : {α : Type u} → Subgroup (Equiv.Perm α) → Prop
  | finite {α : Type u} [Finite α] (H : Subgroup (Equiv.Perm α)) : CellularGenerated H
  | sum {α β : Type u} {H : Subgroup (Equiv.Perm α)} {K : Subgroup (Equiv.Perm β)} :
      CellularGenerated H → CellularGenerated K → CellularGenerated (cellularSum H K)
  | copies {α : Type u} {H : Subgroup (Equiv.Perm α)} : CellularGenerated H → CellularGenerated (cellularCopies H)
  | conjugate {α β : Type u} {H : Subgroup (Equiv.Perm α)} (e : α ≃ β) :
      CellularGenerated H → CellularGenerated (H.map e.permCongrHom.toMonoidHom)
  | supergroup {α : Type u} {H K : Subgroup (Equiv.Perm α)} : H≤K → CellularGenerated H → CellularGenerated K

end KiwiLean.R418

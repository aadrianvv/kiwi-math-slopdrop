module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerBasisHilbert
public import KiwiLean.SpeyerP2aFullSupport.SpeyerTangentProduct
public import KiwiLean.SpeyerP2aFullSupport.SpeyerLatticeTransport
public import Mathlib.Combinatorics.Matroid.Sum

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set
open scoped BigOperators Classical MonoidAlgebra
variable {m n k : ℕ}

def joinVec {R : Type*} [AddCommGroup R] (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1))
    (p : ZeroSumVec m R × ZeroSumVec n R) : ZeroSumVec k R :=
  ⟨Sum.elim p.1.val p.2.val ∘ e.symm, by
    change ∑ i, Sum.elim p.1.val p.2.val (e.symm i) = 0
    rw [Equiv.sum_comp, Fintype.sum_sum_type]
    have h₁ : ∑ i, p.1.val i = 0 := p.1.property
    have h₂ : ∑ i, p.2.val i = 0 := p.2.property
    exact by simp only [Sum.elim_inl,Sum.elim_inr,h₁,h₂,add_zero]⟩

theorem joinVec_injective {R : Type*} [AddCommGroup R]
    (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1)) :
    Function.Injective (joinVec (R:=R) e) := by
  intro p q H
  apply Prod.ext
  · apply Subtype.ext
    funext j
    have E := congrArg (fun x : ZeroSumVec k R => x.val (e (.inl j))) H
    simpa [joinVec] using E
  · apply Subtype.ext
    funext j
    have E := congrArg (fun x : ZeroSumVec k R => x.val (e (.inr j))) H
    simpa [joinVec] using E

def joinRoot (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1)) :
    RootLattice m × RootLattice n →* RootLattice k where
  toFun p := Multiplicative.ofAdd (joinVec e (p.1.toAdd,p.2.toAdd))
  map_one' := by
    change joinVec (R:=ℤ) e (0,0)=0
    apply Subtype.ext; funext j
    change Sum.elim ((0 : ZeroSumVec m ℤ).val) ((0 : ZeroSumVec n ℤ).val) (e.symm j) = 0
    cases e.symm j <;> rfl
  map_mul' x y := by
    change joinVec e (x.1.toAdd+y.1.toAdd,x.2.toAdd+y.2.toAdd) =
      joinVec e (x.1.toAdd,x.2.toAdd)+joinVec e (y.1.toAdd,y.2.toAdd)
    apply Subtype.ext; funext j
    change Sum.elim (fun i => x.1.toAdd.val i+y.1.toAdd.val i)
      (fun i => x.2.toAdd.val i+y.2.toAdd.val i) (e.symm j) =
      Sum.elim x.1.toAdd.val x.2.toAdd.val (e.symm j)+Sum.elim y.1.toAdd.val y.2.toAdd.val (e.symm j)
    cases e.symm j <;> rfl

theorem joinRoot_injective (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1)) :
    Function.Injective (joinRoot e) := by
  intro a b h
  have E := joinVec_injective e h
  exact Prod.ext (congrArg Prod.fst E) (congrArg Prod.snd E)

def joinReal (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1)) :
    RealZeroSum m × RealZeroSum n →ₗ[ℝ] RealZeroSum k where
  toFun p := ⟨(joinVec e (⟨p.1.val,p.1.property⟩,⟨p.2.val,p.2.property⟩)).val,
    (joinVec e (⟨p.1.val,p.1.property⟩,⟨p.2.val,p.2.property⟩)).property⟩
  map_add' x y := by
    apply Subtype.ext; funext j
    change Sum.elim (fun i => x.1.val i+y.1.val i) (fun i => x.2.val i+y.2.val i) (e.symm j) =
      Sum.elim x.1.val x.2.val (e.symm j)+Sum.elim y.1.val y.2.val (e.symm j)
    cases e.symm j <;> rfl
  map_smul' c p := by
    apply Subtype.ext; funext j
    change Sum.elim (fun i => c*p.1.val i) (fun i => c*p.2.val i) (e.symm j) =
      c*Sum.elim p.1.val p.2.val (e.symm j)
    cases e.symm j <;> rfl

theorem joinRootReal_comm (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1))
    (x : RootLattice m × RootLattice n) :
    rootEmbed k (Additive.ofMul (joinRoot e x)) =
      joinReal e (rootEmbed m (Additive.ofMul x.1), rootEmbed n (Additive.ofMul x.2)) := by
  apply Subtype.ext; funext j
  change ((Sum.elim x.1.toAdd.val x.2.toAdd.val (e.symm j) : ℤ):ℝ) = Sum.elim _ _ (e.symm j)
  cases e.symm j <;> rfl

#print axioms joinRootReal_comm
end KiwiLean.Speyer.Structure

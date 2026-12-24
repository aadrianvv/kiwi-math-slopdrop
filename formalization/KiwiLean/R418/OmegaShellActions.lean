import KiwiLean.R418.CellularActions
import Mathlib.Basic.Denumerable
import Mathlib.Logic.Equiv.Prod

/-! True first-coordinate quotient in a Lachlan omega-partition. It is enough for each
individual infinite shell to have all its permutations lift with the rest of the domain
fixed. Joint independent moves, hence an actual generated cellular subgroup of the
quotient, are derived rather than assumed. Exceptional points merely form a finite set. -/
namespace KiwiLean.R418
open Finset
universe u
namespace OmegaShell
variable {X E β H : Type u}

/-- The full countable symmetric action is generated, in the same universe as the
original orbit domain, including the empty/finite-degree boundary. -/
theorem full_symmetric_generated (X : Type u) [Countable X] : CellularGenerated (⊤ : Subgroup (Equiv.Perm X)) := by
  rcases finite_or_infinite X with f|f
  · let : Finite X := f; exact .finite _
  · let : Infinite X := f
    let : Denumerable X := (nonempty_denumerable X).some
    let U := PUnit.{u+1}
    let e : ℕ×U ≃ X := (Equiv.prodPUnit ℕ).trans (Denumerable.eqv X).symm
    exact .supergroup le_top (.conjugate e (.copies (.finite (⊥ : Subgroup (Equiv.Perm U)))))

def bySort (n : ℕ) (X : Type u) : (Fin n→Equiv.Perm X) →* Equiv.Perm (Fin n×X) where
  toFun := Equiv.prodCongrRight
  map_one' := Equiv.ext (fun _=>rfl)
  map_mul' _ _ := Equiv.ext (fun _=>rfl)

/-- Peel off a whole infinite shell, not one of its points. -/
private def splitHead (n : ℕ) (X : Type u) : (X ⊕ Fin n×X) ≃ Fin (n+1)×X where
  toFun := Sum.elim (fun x=>(0,x)) (fun p=>(p.1.succ,p.2))
  invFun p := Fin.cases (.inl p.2) (fun j=>.inr (j,p.2)) p.1
  left_inv := by rintro (x|⟨j,x⟩) <;> rfl
  right_inv := by rintro ⟨j,x⟩; induction j using Fin.cases <;> rfl

/-- All independent per-sort motions are themselves a cellular group on finitely many
countable sorts. Sorting does not name any particular element of a sort. -/
theorem independent_sorts_generated (n : ℕ) (X : Type u) [Countable X] :
    CellularGenerated (bySort n X).range := by
  induction n with
  | zero => exact .finite _
  | succ n ih =>
    let e := splitHead n X
    apply CellularGenerated.supergroup _ (CellularGenerated.conjugate e (CellularGenerated.sum (full_symmetric_generated X) ih))
    rintro g ⟨h,⟨⟨p,q⟩,hpq,eq⟩,rfl⟩
    obtain ⟨a,ha⟩ := hpq.2
    change bySort n X a=q at ha
    refine ⟨Fin.cases p a,?_⟩
    apply Equiv.ext
    rintro ⟨i,x⟩
    rw [←eq,←ha]
    induction i using Fin.cases <;> rfl

/-- At the index level a lifted local permutation has no effect on exceptional points. -/
def shellHom (E : Type u) (n : ℕ) (X : Type u) : (Fin n→Equiv.Perm X)→*Equiv.Perm (E ⊕ Fin n×X) where
  toFun s := Equiv.sumCongr (Equiv.refl E) (bySort n X s)
  map_one' := Equiv.ext (by rintro (x|x) <;> rfl)
  map_mul' _ _ := Equiv.ext (by rintro (x|x) <;> rfl)

theorem shell_range_generated (E : Type u) [Finite E] (n : ℕ) (X : Type u) [Countable X] :
    CellularGenerated (shellHom E n X).range := by
  apply CellularGenerated.supergroup _ (CellularGenerated.sum (.finite (⊥ : Subgroup (Equiv.Perm E))) (independent_sorts_generated n X))
  rintro g ⟨⟨h,p⟩,hp,rfl⟩
  obtain ⟨s,rfl⟩ := hp.2
  have hh : h=1 := hp.1
  subst h
  exact ⟨s,rfl⟩

/-- A subgroup of a finite product which contains every single-coordinate move contains
the whole product, even when the groups of moves are not commutative. -/
private theorem all_of_single {K : Type*} [Group K] {n : ℕ} (S : Subgroup (Fin n→K))
    (single : ∀i v,(fun j=>if j=i then v else 1)∈S) (s:Fin n→K) : s∈S := by
  classical
  have partial' (T:Finset (Fin n)) : (fun j=>if j∈T then s j else 1)∈S := by
    induction T using Finset.induction_on with
    | empty =>
      have eq : (fun j:Fin n=>if j∈(∅:Finset (Fin n)) then s j else 1)=(1:Fin n→K) := funext (fun j=>ite_eq_right (notMem_empty j))
      rw [eq]; exact S.one_mem
    | @insert a T h ih =>
      have eq : (fun j=>if j∈insert a T then s j else 1) = (fun j=>if j=a then s a else 1) * (fun j=>if j∈T then s j else 1) := by
        funext j; by_cases e:j=a
        · subst j; simp [h]
        · simp [e]
      rw [eq]; exact S.mul_mem (single a (s a)) ih
  simpa using partial' Finset.univ

/-- Actual quotient recognition from the one-shell lifts. `X` can be any countable
index sort, and a shell move need not act trivially *inside* any fibre. -/
theorem cellular_shell_of_supported_moves {n : ℕ} [Finite E] [Countable X] [Group H]
    (ρ:H→*Equiv.Perm β) (Q:Subgroup (Equiv.Perm β)) (cover:ρ.range≤Q) (chart:β ≃ E ⊕ Fin n×X)
    (moves:∀i:Fin n,∀v:Equiv.Perm X,∃g:H,∀b,chart (ρ g b)=shellHom E n X (fun j=>if j=i then v else 1) (chart b)) :
    CellularGenerated Q := by
  let e := chart.symm
  let S := (Q.comap e.permCongrHom.toMonoidHom).comap (shellHom E n X)
  have one (i:Fin n) (v:Equiv.Perm X) : (fun j=>if j=i then v else 1)∈S := by
    obtain ⟨g,hg⟩ := moves i v
    change e.permCongrHom (shellHom E n X _)∈Q
    have Eq : e.permCongrHom (shellHom E n X (fun j=>if j=i then v else 1))=ρ g := by
      apply Equiv.ext; intro z
      change chart.symm (shellHom E n X (fun j=>if j=i then v else 1) (chart z))=ρ g z
      exact chart.symm_apply_eq.mpr (hg z).symm
    rw [Eq]; exact cover ⟨g,rfl⟩
  apply CellularGenerated.supergroup _ (CellularGenerated.conjugate e (shell_range_generated E n X))
  rintro h ⟨p,⟨s,rfl⟩,rfl⟩
  exact all_of_single S one s

#print axioms independent_sorts_generated
#print axioms cellular_shell_of_supported_moves
end OmegaShell
end KiwiLean.R418

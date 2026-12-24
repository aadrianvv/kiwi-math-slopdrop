import KiwiLean.R412.SearchScriptBehaviour
import KiwiLean.R412.RationalTemporary

/-! Reindex the entire first-success ordered list without silently adding
selectors. Equality covers the winning base edge and its actual rational
coordinate, even when two selectors tie, a port is shared, or no selector
matches. This is the invariant needed by the emitted subdivision drawer. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Perturbation.Exact
open Bump.Exact Shifts.Exact
variable {X E A B : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]

structure Name.SameDisplay (N P : Name X E) : Prop where
  edge : N.base N.g=P.base P.g
  pos : ∀ S t,N.global S t=P.global S t
  determines : ∀ (S : Signals X E) (d : X → X → ℚ) (l M k : ℕ) (c : Paint X l M)
    (σ : Slots X E l M → Fin k) (x : X),N.classify S d c σ x=P.classify S d c σ x

namespace PanelForms
variable {V F K : Type} [Fintype F] [Fintype K] {v e t : ℕ} (p : Form E v e t)
  (tag : X → Bool) (i : V ≃ Fin v) (j : F ≃ Fin e) (l : K ≃ Fin t) {N : Name X E}
  (h : read i j l p tag=N)
include h in
theorem display_read : (interpret p tag).SameDisplay N := by
  let Q := interpret p tag
  have H := (read_relabel p tag i j l).trans h
  have E₀ : (Q.relabel i j l).base (Q.relabel i j l).g=Q.base Q.g :=
    congrArg Q.base (j.apply_symm_apply Q.g)
  have P₀ (s : Signals X E) (u : ℚ) : (Q.relabel i j l).global s u=Q.global s u :=
    congrArg (fun f : Q.F => Q.sign f * (u-Q.shift s f)) (j.apply_symm_apply Q.g)
  exact ⟨E₀.symm.trans (congrArg (fun A : Name X E => A.base A.g) H),
    fun s u => (P₀ s u).symm.trans (congrArg (fun A : Name X E => A.global s u) H),
    fun s d _ _ _ c σ x => classify_read p tag h s d c σ x⟩
end PanelForms

namespace Accepted
variable {q M k m : ℕ} (a : Accepted X E M m q k) (port : E → X → Bool)
  (N : A → Name X E) (P : B → Name X E) (j : A → B) (h : ∀ i,(N i).SameDisplay (P (j i)))
include h

theorem candidate_read (x : X) (i : A) : a.candidate port N x i=a.candidate port P x (j i) := by
  simp only [candidate,(h i).determines,(h i).edge,(h i).pos]

theorem locate_read (x : X) (r : List A) :
    a.locate port P x (r.map j)=(a.locate port N x r).map (fun p => (j p.1,p.2)) := by
  induction r with
  | nil => rfl
  | cons i rr ih =>
    simp only [List.map_cons,locate,←a.candidate_read port N P j h x i]
    cases a.candidate port N x i
    · exact ih
    rfl

theorem display_read (r : List A) : a.display port N r=a.display port P (r.map j) := by
  have H := a.locate_read port N P j h
  change Display.mk _ _ _ = Display.mk _ _ _
  congr 1
  · funext e x
    change (if _ then _ else _) = (if _ then _ else _)
    rw [H]
    split
    · rfl
    cases a.locate port N x r with
    | none => rfl
    | some p => exact congrArg (fun f => decide (f=e)) (h p.1).edge
  funext e x
  change (if _ then _ else _) = (if _ then _ else _)
  rw [H]
  split
  · rfl
  cases a.locate port N x r with
  | none => rfl
  | some p => exact (h p.1).pos _ _

#print axioms display_read
end Accepted
end KiwiLean.R412.Perturbation.Exact

import KiwiLean.R412.SearchCutCoordinates
import KiwiLean.R412.SearchPanelForms
import KiwiLean.R412.GuardNames

/-! Renaming the private vertices, edges and leaves of a candidate panel
preserves the *values* computed by every sharing/classification call, even
on an invalid physical guess and even at a rational equality or a tie.
The draw uses source vertices and global edges only, so no tape is changed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 650000
open Finset
namespace KiwiLean.R412.Perturbation.Exact

namespace Name
open Bump.Exact Shifts.Exact
variable {V F K X E : Type} [Fintype F] [Fintype K] (A : Name X E)
  (i : V ≃ A.V) (j : F ≃ A.F) (t : K ≃ A.K)

abbrev relabel : Name X E where
  V := V
  F := F
  K := K
  side f x := A.side (j f) (i x)
  u f := i.symm (A.u (j f))
  v f := i.symm (A.v (j f))
  base f := A.base (j f)
  reverse f := A.reverse (j f)
  back f := A.back (j f)
  front f := A.front (j f)
  root := i.symm A.root
  leaf x := i.symm (A.leaf (t x))
  tag := A.tag
  g := j.symm A.g
  a := t.symm A.a
  b := t.symm A.b

variable (S : Signals X E)

def ownAt (z : A.F → ℚ) := (A.cuts S).owns A.root A.leaf A.g A.a A.b z
def atHead (z : A.F → ℚ) := (A.cuts S).point A.root A.leaf A.a A.b z (A.u A.g)

theorem relabel_cuts : (A.relabel i j t).cuts S = (A.cuts S).relabel i j := rfl

theorem relabel_ownAt (z : A.F → ℚ) : (A.relabel i j t).ownAt S (z ∘ j) = A.ownAt S z :=
  Cuts.relabel_owns (A.cuts S) i j t A.root A.leaf A.g A.a A.b z

theorem relabel_atHead (z : A.F → ℚ) : (A.relabel i j t).atHead S (z ∘ j) = A.atHead S z := by
  let Q := A.cuts S
  change (Q.relabel i j).point (i.symm A.root) (Cuts.privateLeaf i t A.leaf) (t.symm A.a)
    (t.symm A.b) (z ∘ j) (i.symm (A.u (j (j.symm A.g)))) = _
  rw [Cuts.relabel_point,Equiv.apply_symm_apply,Equiv.apply_symm_apply]; rfl

variable [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  {l M k : ℕ} (d : X → X → ℚ) (c : Paint X l M) (σ : Slots X E l M → Fin k)

theorem relabel_scores (x : X) :
    ((A.relabel i j t).channels S).scores d c x σ = (A.channels S).scores d c x σ ∘ j := rfl

private theorem sameOwn (x : X) :
    (A.relabel i j t).ownAt S (((A.relabel i j t).channels S).scores d c x σ) =
      A.ownAt S ((A.channels S).scores d c x σ) :=
  (congrArg ((A.relabel i j t).ownAt S) (A.relabel_scores i j t S d c σ x)).trans
    (A.relabel_ownAt i j t S ((A.channels S).scores d c x σ))

private theorem sameHead (x : X) :
    (A.relabel i j t).atHead S (((A.relabel i j t).channels S).scores d c x σ) =
      A.atHead S ((A.channels S).scores d c x σ) :=
  (congrArg ((A.relabel i j t).atHead S) (A.relabel_scores i j t S d c σ x)).trans
    (A.relabel_atHead i j t S ((A.channels S).scores d c x σ))

private theorem classify_fields (x : X) : A.classify S d c σ x =
    let z := (A.channels S).scores d c x σ
    if A.tag x && A.ownAt S z then some (A.atHead S z) else none := rfl

theorem relabel_classify (x : X) :
    (A.relabel i j t).classify S d c σ x=A.classify S d c σ x := by
  simp only [classify_fields,sameOwn A i j t S d c σ x,sameHead A i j t S d c σ x]

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] in
theorem relabel_shield (aux : Finset X) (C : ℚ) (x : X) :
    (A.relabel i j t).shield S aux C d x = A.shield S aux C d x := by
  apply Bool.eq_iff_iff.mpr
  simp only [shield,Bool.and_eq_true,decide_eq_true_iff,Equiv.apply_symm_apply]

private theorem sharing_fields (aux : Finset X) (C r : ℚ) (x y : X) :
    A.sharingSafe S aux C d c r σ x y =
      let z := fun x => (A.channels S).scores d c x σ
      ((A.shield S aux C d x && A.ownAt S (z x)) && (A.shield S aux C d y && A.ownAt S (z y)) &&
      (⌊A.atHead S (z x)/r⌋ == ⌊A.atHead S (z y)/r⌋)) := rfl

theorem relabel_sharingSafe (aux : Finset X) (C r : ℚ) (x y : X) :
    (A.relabel i j t).sharingSafe S aux C d c r σ x y = A.sharingSafe S aux C d c r σ x y := by
  simp only [sharing_fields,A.relabel_shield,sameOwn A i j t S d c σ,sameHead A i j t S d c σ]

#print axioms relabel_classify
#print axioms relabel_sharingSafe
end Name
end KiwiLean.R412.Perturbation.Exact

import KiwiLean.R412.SearchPanelEquiv
import KiwiLean.R412.SearchPanelScripts

/-! A recovered local panel computes the original classifier and bad-bin
predicate for every tape. The entire ordered menu is therefore the right
one at every individual argument, not only a cardinality-matched list. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 650000
open Finset
noncomputable section
namespace KiwiLean.R412.Perturbation.Exact.PanelForms
open Bump.Exact Shifts.Exact
variable {X E V F K : Type} {v e t : ℕ} [Fintype F] [Fintype K]
  (p : Form E v e t) (tag : X → Bool) (i : V ≃ Fin v) (j : F ≃ Fin e) (l : K ≃ Fin t)

theorem read_relabel : (interpret p tag).relabel i j l=read i j l p tag := by
  rcases p with ⟨_,_,_,_,_,_,_,_,_,_,_,_⟩
  rfl

variable {i j l} {N : Name X E} (h : read i j l p tag=N)
  [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] (S : Signals X E)
  {q M n : ℕ} (d : X → X → ℚ) (c : Paint X q M) (σ : Slots X E q M → Fin n)
include h
theorem classify_read (x : X) :
    (interpret p tag).classify S d c σ x=N.classify S d c σ x := by
  have H := (read_relabel p tag i j l).trans h
  exact ((interpret p tag).relabel_classify i j l S d c σ x).symm.trans
    (congrArg (fun A : Name X E => A.classify S d c σ x) H)

theorem sharing_read (aux : Finset X) (C r : ℚ) (x y : X) :
    (interpret p tag).sharingSafe S aux C d c r σ x y=N.sharingSafe S aux C d c r σ x y := by
  have H := (read_relabel p tag i j l).trans h
  exact ((interpret p tag).relabel_sharingSafe i j l S d c σ aux C r x y).symm.trans
    (congrArg (fun A : Name X E => A.sharingSafe S aux C d c r σ x y) H)

#print axioms classify_read
#print axioms sharing_read
end KiwiLean.R412.Perturbation.Exact.PanelForms

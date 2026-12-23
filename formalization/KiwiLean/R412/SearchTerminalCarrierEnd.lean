import KiwiLean.R412.SearchTerminalCarrierBins
import KiwiLean.R412.SearchTerminalCarrierLane
import KiwiLean.R412.SearchTerminalCarrierRender
import KiwiLean.R412.PriceSubmit

/-! Transport the original terminal outcome, including every finite
preflight, greedy ordered path, and scored verification. This avoids
reconstructing unused LP columns merely to rename a terminal report. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.Perturbation.Exact.Carrier
open Routing Bump.Exact Stretch.Cone.Run Scheme.Catalogue.Junctions PrivateGrid
variable {X X' E E' I I' B Y Y' F F' A A' V G : Type}
  [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
  [Fintype F] [DecidableEq F] [Fintype F'] [DecidableEq F']
  [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype G] [DecidableEq G]
variable (i : X≃X') (j : E≃E') (h : F≃F') (k : B≃G) (y : Y≃Y')
variable {l M m gsize : ℕ} {N : Type}

theorem lane_order_map (s : Accepted X E M m l gsize) (p : E→X→Bool) (names : A→Name X E)
    (r : List A) (rows : List X) (U : ℚ) (e : E) (left right : X) (closed : Bool) (d : X→X→ℕ) :
    (Lane.ofDisplay ((accepted i j s).display (ports i j p) (name i j∘names) r) (rows.map i)
      U (j e) (i left) (i right) closed).greedy (Greedy.mappedDist i d)=
      ((Lane.ofDisplay (s.display p names r) rows U e left right closed).greedy d).map i := by
  rw [accepted_display,←Lane.rename_ofDisplay, Lane.rename_greedy]

theorem frame_verify_map (Z : Frame (X⊕B) F) (D : Diagram Y F) (u : Y→X⊕B)
    (g : Adj V) (mt : V→X⊕B) (N : ℕ) :
    ((Z.rename (i.sumCongr k)).reedge h).verify (D.renameHost y h) ((i.sumCongr k)∘u∘y.symm)
      g ((i.sumCongr k)∘mt) N=Z.verify D u g mt N := by
  rw [show (i.sumCongr k)∘u∘y.symm=((i.sumCongr k)∘u)∘y.symm from rfl,Frame.reedge_verify,Frame.rename_verify]

/-- Equivalence of the actual finite menu branch labels. A rejection
is not treated as an extra retry. -/
theorem guardBranch_map {Z : Bins X E A} [Fintype A]
    (s : Accepted X E M m l gsize) (ok : Bool) :
    (if ok&&(bins i j Z).permit l M gsize then
        if (bins i j Z).crowded (paint i s.colors) (grid i j s.grid) then none else some (some (accepted i j s))
      else some none)=
    (if ok&&Z.permit l M gsize then
        if Z.crowded s.colors s.grid then none else some (some s)
      else some none).map (Option.map (accepted i j)) := by
  rw [bins_permit,bins_crowded]
  split <;> try rfl
  split <;> rfl

#print axioms lane_order_map
#print axioms frame_verify_map
#print axioms guardBranch_map
end KiwiLean.R412.Perturbation.Exact.Carrier

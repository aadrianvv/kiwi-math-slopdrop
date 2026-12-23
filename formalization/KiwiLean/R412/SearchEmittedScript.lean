import KiwiLean.R412.SearchMenuEquivalence
import KiwiLean.R412.SearchWrittenReport

/-! Specialization to one actual source-order prepared row.  The selector
menu put in its printed deck is a stock script, with exact finite order,
both guard relations, all preflight data, and the true number of pegs. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 260000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Bump.Exact Perturbation Perturbation.Exact Shifts.Exact Stretch.Cone.Run Spread
variable {X : Type} [Fintype X] [DecidableEq X] {h D : ℕ} {b : Shape h} {g : Adj X}
  {xs : List X} {c : b.Clues X} (w : b.PreparedRow g xs c D) (o : X) (hx : ∀x,x∈xs)

include hx in
theorem listed_auxiliary :
    ((b.points xs).filter extra).toFinset=(w.scheme o).auxiliary := by
  ext x
  simp only [List.mem_toFinset,List.mem_filter,b.points_complete hx,Scheme.auxiliary,mem_filter,mem_univ,true_and]
  exact w.extra_models o x

theorem auxiliary_count : (w.scheme o).auxiliary.card=Fintype.card b.Nodes := by
  have eq : (w.scheme o).auxiliary=univ.image (Sum.inr : b.Nodes → b.Points (X:=X)) := by
    ext x
    simp only [Scheme.auxiliary,mem_filter,mem_univ,true_and,mem_image,←w.extra_models o]
    cases x <;> simp [extra]
  rw [eq,card_image_of_injective _ Sum.inr_injective,card_univ]

theorem emitted_script_exact (C : (w.scheme o).Catalogue)
    (f : ∀ z,Fintype (C.panel z).V) (cap : ∀z,@Fintype.card (C.panel z).V (f z)≤Fintype.card b.Nodes) :
    ∃ (s : b.Script) (u : Fin s.1.val ≃ C.Pick), s ∈ b.scripts ∧
      (List.finRange _).map u=(univ : Finset C.Pick).toList ∧
      (∀ j,(PanelForms.selector s w.tag j).SameDisplay (C.orderedName (u j))) ∧
      Menu.SameTests (w.renderMenu s) (C.menu w.feed extra) (u.prodCongr (Equiv.refl _)) := by
  obtain ⟨s,u,hs,ord,nam⟩:=C.compiled_script_exact (Equiv.refl _) w.tag (fun _=>rfl) (Fintype.card b.Nodes) f cap
  refine ⟨s,u,hs,ord,fun j=>(nam j).display,?_,fun _=>rfl,rfl,rfl,?_⟩
  · intro j;exact nam j.1
  exact (w.auxiliary_count o).symm.trans (C.extra_eq (w.extra_models o)).symm

#print axioms emitted_script_exact
#print axioms listed_auxiliary
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow

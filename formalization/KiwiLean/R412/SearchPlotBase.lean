import KiwiLean.R412.SearchCalibratedTrace
import KiwiLean.R412.ConeList
import KiwiLean.R412.SectorScheme

/-! # The LP input of a source graph, its actual forest, and a valid guessed row
The forest is the deterministic, finite weighted low-stretch-tree algorithm on
the augmented Boolean graph. Its output size and the calibration properties
are proved, rather than supplied as a hypothetical low-stretch-tree oracle.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 850000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Physical
open Adaptive Markers Stretch.Cone.Run Perturbation Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h) [Fintype X] [DecidableEq X]

abbrev Zs := P.shape.Points (X := X)
abbrev count := Fintype.card (P.Zs)
abbrev trees (g : Adj X) (xs : List X) (o : X) :=
  forest (P.shape.augmented g P.clues) (P.shape.points xs) (Sum.inl o)

private theorem sameCardBound {W : Type*} {f g : Fintype W} {n : ℕ}
    (he : @Fintype.card W f ≤ n) : @Fintype.card W g ≤ n := by
  cases Subsingleton.elim f g; exact he

private theorem sameAllowance {E L : Type*} {e e' : Fintype E} {l l' : Fintype L} {n : ℕ}
    (he : StarPlan.allowance (@Fintype.card E e) (@Fintype.card L l) ≤ n) :
    StarPlan.allowance (@Fintype.card E e') (@Fintype.card L l') ≤ n := by
  cases Subsingleton.elim e e'; cases Subsingleton.elim l l'; exact he

omit [DecidableEq X] [Fintype X] in
theorem actual_cells : Fintype.card (Diagram.Cells P.short) ≤ h := by
  have cap : 3*P.e ≤ h := by have := P.budget; omega
  have old := Incisions.tile_count P.short
  simp only [Fintype.card_fin] at old
  exact sameCardBound (old.trans cap)

omit [DecidableEq X] [Fintype X] in
private theorem star_size : StarPlan.allowance (Fintype.card (Diagram.Cells P.short))
    (Fintype.card (Rays (Incisions.intact P.short))) ≤ directions h := by
  apply StarPlan.allowance_le P.actual_cells
  rw [Fintype.card_prod,Fintype.card_bool]
  have := Fintype.card_subtype_le (fun e : Diagram.Cells P.short => e ∉ Incisions.intact P.short)
  have := P.actual_cells
  omega

omit [DecidableEq X] in
theorem card_two : 2 ≤ P.count := by
  have hn := P.he₀
  let j : Fin P.e := ⟨0,by omega⟩
  let p : P.shape.Nodes := .inl (.inl (P.diagram.src j))
  have hx := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨P.run.owner p⟩)
  have ha := Fintype.card_pos_iff.mpr (show Nonempty P.shape.Nodes from ⟨p⟩)
  change 2 ≤ Fintype.card (X ⊕ P.shape.Nodes)
  rw [Fintype.card_sum]
  omega

/-- The caller may use any certified shortest halo rails. In particular the
canonical masked-BFS parent trace supplies them without inspecting geometry. -/
def plot (g : Adj X) (xs : List X) (o : X) (rails : P.run.oriented.Rails) :
    P.run.oriented.Plot (Fin (P.count^2)) where
  ready := by
    let F (f : Fintype (Diagram.Cells P.short)) :=
      @Terrain.Grounded _ _ _ _ _ _ _ _ _ _ _ _ _ P.run.oriented f
    have changeF {f f' : Fintype (Diagram.Cells P.short)} (h : F f) : F f' :=
      Subsingleton.elim f f' ▸ h
    exact changeF (P.run.grounded P.whole (by simpa only [Fintype.card_fin] using P.he₀))
  rail := rails
  trees i := (member (P.trees g xs o) i.val).graph
  Δ := extent h
  b := directions h
  W := Stretch.allowance 55296 3 P.count
  delta := by change 0 < 10^9*(directions h+1)^4; positivity
  reach := by push_cast [searchRadius]; exact le_rfl
  cap := sameAllowance P.star_size

theorem forest_valid {g : Adj X} (hg : Represents g G) {xs : List X} (hx : ∀ x, x ∈ xs)
    (o : X) (rails : P.run.oriented.Rails) :
    TreeList (Hair.graph G P.run.owner) (P.plot g xs o rails).trees
      (P.plot g xs o rails).W ∧ (P.trees g xs o).length = P.count^2 := by
  have hs := forest_spec (o := (Sum.inl o : P.Zs)) (P.represents_augmented hg)
    (P.shape.points_complete hx) P.run.area.connected P.card_two
  exact ⟨hs.2.1,hs.1⟩

#print axioms forest_valid
end KiwiLean.R412.Routing.Diagram.Search.Physical

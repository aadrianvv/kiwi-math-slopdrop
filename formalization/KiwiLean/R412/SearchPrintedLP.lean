import KiwiLean.R412.SearchRawLP

/-! The row prints *both* an ordinary column number and a visit order for all
LP inequalities. The generator is parametric in fixed-host symbol orders,
not a source-dependent classical enumeration. Its label order is built from
the source list, the actual computed site counts, and the declared forest
range. No source-dependent choices are made to order a hidden type. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Adaptive
variable {h : ℕ} (b : Shape h)

structure HostPrint where
  word : b.WordOrder
  everyEdge : ∀ e, e ∈ word.edges
  rays : Printed b.RawRays

noncomputable def standardPrint : b.HostPrint where
  word := b.standardWords
  everyEdge := b.standardWords_covers
  rays := ⟨Finset.univ.toList, Finset.nodup_toList _,fun _ => Finset.mem_toList.mpr (Finset.mem_univ _)⟩

namespace PreparedRow
open Markers Stretch.Cone.Run Spread
variable {b} {X : Type} [Fintype X] [DecidableEq X] {D : ℕ} {g : Adj X}
  {xs : List X} {c : b.Clues X} (w : b.PreparedRow g xs c D)

abbrev levelCount := ScaleTable.last (count (b := b) (X := X)) (directions h)
abbrev Column := RawMatrix.Columns (b.Points (X := X)) w.Label (b.rowSteps g c D w.tag)
  (levelCount (b := b) (X := X))
abbrev numCols := Fintype.card w.Column
abbrev Row := RawMatrix.Rows (b.Points (X := X)) w.Label b.RawRays (b.rowSteps g c D w.tag)
  (levelCount (b := b) (X := X)) w.numCols

theorem ordered_label_cover (p : b.HostPrint) (hx : ∀ x, x ∈ xs) (i : w.Label) :
    i ∈ w.labelList p.word := by
  rcases i with ⟨⟨e,j⟩,t,z⟩
  apply List.mem_dedup.mpr
  exact List.mem_product.mpr ⟨List.mem_sigma.mpr ⟨p.everyEdge e,List.mem_finRange j⟩,
    List.mem_product.mpr ⟨List.mem_finRange t,b.points_complete hx z⟩⟩

structure LPListing (C R : Type) (n : ℕ) where
  column : C ≃ Fin n
  visit : List R
  unique : visit.Nodup
  full : ∀ i, i ∈ visit

abbrev Listing := LPListing w.Column w.Row w.numCols

def listing (p : b.HostPrint) (hx : ∀ x, x ∈ xs) : w.Listing := by
  letI : Printed (b.Points (X := X)) := Printed.cover (b.points xs) (b.points_complete hx)
  letI : Printed w.Label := Printed.cover (w.labelList p.word) (w.ordered_label_cover p hx)
  letI : Printed b.Cells := Printed.cover p.word.edges p.everyEdge
  letI : Printed b.RawRays := p.rays
  let X' := b.Points (X := X)
  let f := b.rowSteps g c D w.tag
  let N := levelCount (b := b) (X := X)
  exact ⟨RawMatrix.number X' w.Label f N rfl,
    RawMatrix.orderedRows X' w.Label f N b.RawRays w.numCols,
    RawMatrix.no_repetition X' w.Label f N b.RawRays w.numCols,
    RawMatrix.covers X' w.Label f N b.RawRays w.numCols⟩

def printedMatrix (p : b.HostPrint) (hx : ∀ x, x ∈ xs) (o : X) :=
  (w.write p.word o).compile (w.listing p hx).column.toEmbedding

variable [Nonempty (TreeId (b := b) (X := X))]

theorem printedMatrix_exact {G : SimpleGraph X} (hg : Represents g G) (hc : G.Connected)
    (hx : ∀ x, x ∈ xs) (hn : 2 ≤ count (b := b) (X := X)) (o : X) :
    w.printedMatrix b.standardPrint hx o =
      (w.scheme o).sheet.matrix (w.listing b.standardPrint hx).column.toEmbedding :=
  w.write_coefficients hg hc hx hn o _

theorem visit_length (p : b.HostPrint) (hx : ∀ x, x ∈ xs) (o : X) :
    (w.listing p hx).visit.length=(w.scheme o).sheet.height w.numCols := by
  classical
  let a := w.listing p hx
  have hp : a.visit.Perm Finset.univ.toList :=
    (List.perm_ext_iff_of_nodup a.unique (Finset.nodup_toList _)).mpr (by simp [a.full])
  rw [←(w.scheme o).sheet.rows_card (m := w.numCols)]
  have lev : a.visit.length=Fintype.card w.Row := by
    simpa only [Finset.length_toList,Finset.card_univ] using hp.length_eq
  exact lev.trans (Fintype.card_congr (Equiv.refl w.Row : w.Row ≃ (w.scheme o).sheet.Rows (m := w.numCols)))

#print axioms printedMatrix_exact
#print axioms visit_length
end PreparedRow
end KiwiLean.R412.Routing.Diagram.Search.Shape

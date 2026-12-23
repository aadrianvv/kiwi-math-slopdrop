import KiwiLean.R412.RecoveredClueTags
import KiwiLean.R412.SearchComponents
import KiwiLean.R412.Tripling

/-! # The source-graph part of an actual search row
A guessed row gives an augmented Boolean adjacency table, the seam tests, the
colour of every auxiliary vertex and thus the colour at its own BFS root. There
is no separate guessed seed colour. The endpoint colours of each physical cell
then give its actual support mask. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Markers Stretch.Cone.Run Recovery
variable {h : ℕ} (b : Shape h) {X : Type} [DecidableEq X] [Fintype X]

abbrev Points := X ⊕ b.Nodes

def augmented (g : Adj X) (c : b.Clues X) : Adj (b.Points (X := X))
  | .inl x,.inl y => g x y
  | .inl x,.inr a | .inr a,.inl x => decide (x = c.1 a)
  | .inr _,.inr _ => false

def points (xs : List X) : List (b.Points (X := X)) :=
  xs.map Sum.inl ++ (Executable.rawNodes b).map Sum.inr

omit [DecidableEq X] [Fintype X] in
theorem points_complete {xs : List X} (hx : ∀ x, x ∈ xs) (z : b.Points (X := X)) :
    z ∈ b.points xs := by
  cases z with
  | inl x => exact List.mem_append_left _ (List.mem_map.mpr ⟨x,hx x,rfl⟩)
  | inr a => exact List.mem_append_right _ (List.mem_map.mpr ⟨a,Executable.rawNodes_complete b a,rfl⟩)

def seamSides : Links ↥b.components b.Outer where
  src e := b.paint (b.2.2.1 e.val)
  dst e := b.paint (b.2.2.2.1 e.val)

def measurements (c : b.Clues X) : Measurements (b.Points (X := X)) b.Seams b.Palette :=
  Tripling.tests b.seamSides (Sum.inl ∘ c.2.1) (Sum.inl ∘ c.2.2)

def colourFrom (g : Adj X) (xs : List X) (c : b.Clues X) (D : ℕ) (root : b.Nodes)
    (x : b.Points (X := X)) : b.Palette × ℕ :=
  readTag (b.augmented g c) (b.points xs) (.inr root) (b.pegTag root)
    (b.measurements c) D (Executable.rawSeams b) x

def colourTable (g : Adj X) (xs : List X) (c : b.Clues X) (D : ℕ) :=
  (Executable.rawNodes b).head?.map (b.colourFrom g xs c D)

def maskFrom (col : b.Points (X := X) → b.Palette) (e : b.Cells) : Finset (b.Points (X := X)) :=
  Finset.univ.filter fun z => b.pegTag (b.pieceSources e) = col z ∨
    b.pegTag (b.pieceTargets e) = col z

omit [DecidableEq X] in
theorem maskFrom_iff (col : b.Points (X := X) → b.Palette) (e : b.Cells)
    (z : b.Points (X := X)) : z ∈ b.maskFrom col e ↔
    b.pegTag (b.pieceSources e) = col z ∨ b.pegTag (b.pieceTargets e) = col z := by
  simp [maskFrom]

/-- Even on wrong inputs the counted vertex/seam probes after distance-table
construction are bounded. The bound is for one output vertex, not all of them. -/
theorem colourFrom_probes (g : Adj X) (xs : List X) (c : b.Clues X) (D : ℕ)
    (o : b.Nodes) (z : b.Points (X := X)) : (b.colourFrom g xs c D o z).2 ≤
    Fintype.card (b.Points (X := X)) * ((b.points xs).length + (Executable.rawSeams b).length) :=
  readTag_probes ..

#print axioms colourFrom_probes
end KiwiLean.R412.Routing.Diagram.Search.Shape

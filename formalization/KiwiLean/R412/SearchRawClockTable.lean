import KiwiLean.R412.SearchAllChartRows
import KiwiLean.R412.SearchRawLP
import KiwiLean.R412.ForestKit

/-! Read all numerical clock tables from one prepared row. There are no
real comparisons: the remote-leg trigger is a rational half-integer test,
including the equality case. The finite route stock and per-edge word
orders are host-only advice; source ranks, vertices and tree weights come
from the same data used by the printed LP. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 3072
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open Adaptive Bump.Exact Perturbation Stretch.Cone.Run Spread
variable {X : Type} [Fintype X] [DecidableEq X] {h D : ℕ} {b : Shape h} {g : Adj X}
  {xs : List X} {c : b.Clues X} (w : b.PreparedRow g xs c D)

def rawLabels (s : b.WordOrder) (o : X) : Bump.Exact.Weights w.Label (b.Points (X := X)) where
  labels := (w.write s o).labels.toFinset
  mass _ := 1/(w.write s o).den
  points := (w.write s o).points

def endOrGap (y : b.Points (X := X)) (F : Parts (b.Points (X := X)) b.Cells) : Bool :=
  y.isRight || decide (∃ i : Fin F.n,
    let r := b.rowRuler g xs c D w.tag (F.edge i)
    10000*(stepD (b := b) (D := D):ℚ) ≤ |r.radial (F.src i)-r.radial (F.dst i)|)

def rawBoard (s : b.WordOrder) (host : Finset (Route b.RawRays)) : Board (b.Points (X := X)) b.RawRays b.Cells where
  routes := b.chartSet w.tag host
  parts x y p := (s.full w.tag x y p).parts
  trigger x y p := w.endOrGap y (s.full w.tag x y p).parts

def rawTables (s : b.WordOrder) (host : Finset (Route b.RawRays)) (o : X) {m : ℕ}
    (J : RawMatrix.Columns (b.Points (X := X)) w.Label (b.rowSteps g c D w.tag)
      (ScaleTable.last (count (b := b) (X := X)) (directions h)) ↪ Fin m) :
    Tables (b.Points (X := X)) w.Label b.RawRays b.Cells
      (ScaleTable.last (count (b := b) (X := X)) (directions h)) m (b.rowSteps g c D w.tag) where
  coor := Pack.coor (RawMatrix.first J)
  vertices := b.points xs
  labels := w.rawLabels s o
  K := (w.write s o).K
  b := directions h
  scale := (w.write s o).scale
  support := b.maskFrom w.tag
  board := w.rawBoard s host
  left e := (b.rowRuler g xs c D w.tag e).left
  site e := (b.rowRuler g xs c D w.tag e).sites
  norm _ := 1000000*(extent h:ℚ)
  columns := RawMatrix.axes J

noncomputable section
variable [Nonempty (TreeId (b := b) (X := X))]

theorem endOrGap_exact (o : X) (y : b.Points (X := X)) (F : Parts (b.Points (X := X)) b.Cells) :
    w.endOrGap y F=true ↔ (w.scheme o).aux y ∨ Tables.gap (w.scheme o).sheet F := by
  have hy : y.isRight=true ↔ (w.scheme o).aux y := by cases y <;> simp [scheme]
  simp only [endOrGap,Bool.or_eq_true,hy,decide_eq_true_iff]
  apply or_congr_right
  apply exists_congr
  intro i
  change (10000*(stepD (b := b) (D := D):ℚ) ≤ |(_ : ℚ)-_|) ↔
    (10000*(stepD (b := b) (D := D):ℝ) ≤ |((_ : ℚ):ℝ)-((_ : ℚ):ℝ)|)
  norm_cast

private theorem value_true (q : Prop) {v : Decidable q} : @decide q v=true ↔ q :=
  @decide_eq_true_iff q v

theorem rawTables_exact {G : SimpleGraph X} (hg : Represents g G) (hc : G.Connected)
    (hx : ∀ x, x ∈ xs) (hn : 2 ≤ count (b := b) (X := X)) (o : X)
    (J : (w.scheme o).sheet.Columns ↪ Fin (w.scheme o).sheet.size) :
    w.rawTables b.standardWords (Route.candidates b.RawRays) o J =
      { (w.scheme o).tables with
        vertices := b.points xs
        coor := (w.scheme o).sheet.coor J
        columns := (w.scheme o).sheet.axes J } := by
  let A := w.scheme o
  let M := w.write b.standardWords o
  have H := w.write_represents hg hc hx hn o
  have labels : w.rawLabels b.standardWords o=A.rationalLabels := by
    have Hs : M.labels.toFinset=A.sheet.labels.labels := by
      ext i
      exact List.mem_toFinset.trans (H.labels.mem_iff.trans Finset.mem_toList)
    change Bump.Exact.Weights.mk M.labels.toFinset (fun _ => 1/(M.den:ℚ)) M.points=_
    rw [Hs,H.points,H.den]; rfl
  have board : w.rawBoard b.standardWords (Route.candidates b.RawRays)=A.tables.board := by
    have tr := b.chartSet_exact w.tag w.ok.2.1
    have ps := b.allParts_exact w.tag w.ok.2.1
    change Board.mk _ _ _ = Board.mk _ _ _
    congr 1
    · exact funext fun _ => funext fun _ => tr _ _
    · exact funext fun _ => funext fun _ => funext fun _ => ps _ _ _
    funext x y p
    apply Bool.eq_iff_iff.mpr
    apply (w.endOrGap_exact o _ _).trans
    rw [ps]
    exact (value_true _).symm
  change Tables.mk _ _ _ _ _ _ _ _ _ _ _ _ = Tables.mk _ _ _ _ _ _ _ _ _ _ _ _
  rw [labels,board]; rfl

#print axioms rawTables_exact
end
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow

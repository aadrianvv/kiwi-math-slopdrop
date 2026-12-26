import KiwiLean.R404.Dec26TrueBoardEdit
import KiwiLean.R404.Dec26TrueGrowingFlags
/-! Full finite enlargement comparison at actual integer dilations:
no ghost room flags, geometry provider or unknown comparison law.
Only the four explicit local error classes from the path proof remain.
The enlarged room needs neither its own cover nor its own chart system. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

theorem scaled_board_edit {ρ:Type*}[Fintype ρ][Nonempty ρ]{D P Q D':Rect}
    {c:ρ→ Site}{x y:Site}{N d r h k b R e w n:ℕ}(gap:2*e<n)
    (wide:(Frame.scaleRect D n).inside D')(thin:D'.inside ((Frame.scaleRect D n).grow e))
    (mid:midWidth k (n*r) h=n*w)
    (L:Layout (Frame.scaleRect D n) (Frame.scaleRect P n) (Frame.scaleRect Q n)
      (fun j=>magnify n (c j)) x y N (n*d) (n*r) h k b R):
    let B:=Frame.scaleRect D n;let T:=Frame.scaleRect P n;let U:=Frame.scaleRect Q n
    let C:=fun j=>magnify n (c j)
    {ω|¬(SingleMove.linkRead B T U false ω↔SingleMove.linkRead D' T U false ω)}⊆
      ((SingleMove.charge B T U R ∪ ⋃i:Port ρ N,gateLoss (vertexCenter C (n*d) (n*r) i) (n*r) h) ∪
        ⋃i:ρ×CornerIndex,cornerLoss (panelCorners B C (n*d) i) (n*r+(h+2)) b) ∪
        ⋃v:Atom ρ N,movingShoulderLoss B D' C (n*d) (n*r) h e v:=by
  dsimp only
  apply board_edit_bad_events L wide thin
  · intro j
    dsimp only
    rw [room_box_scaled,mid]
    exact clear_grows_fixed_ports gap thin
  · intro j i
    exact shoulder_bits_grow_fixed_ports D c d r gap thin j i
  exact actual_side_grows D c d gap thin

#print axioms scaled_board_edit
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

import KiwiLean.R404.Dec26GrowingShoulderMargin
import KiwiLean.R404.Dec26ProgramCoefficients
import KiwiLean.R404.Dec26EligibleSegmentAtoms
/-! All board-dependent deterministic flags in the detector survive
thin outward perturbation of a lattice dilation keeping the two
physical segments fixed. Sharp separation is arithmetic after
dilation, even when a chart and the board meet along one face. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

theorem clear_grows_fixed_ports {D P Q V D':Rect}{e n k:ℕ}(gap:2*e<n)
    (thin:D'.inside ((Frame.scaleRect D n).grow e))
    (old:clearRoom (Frame.scaleRect V n) (Frame.scaleRect D n)
      (Frame.scaleRect P n) (Frame.scaleRect Q n) (n*k)):
    clearRoom (Frame.scaleRect V n) D' (Frame.scaleRect P n) (Frame.scaleRect Q n) (n*k):=by
  have sm:clearRoom V D P Q k:=(clear_room_scaled V D P Q k (by omega:0<n)).mp old
  apply clear_under_skims gap sm (Rect.self_grow _ _) (Rect.inside_sub thin)
  · rw [grow_scaled]
    exact Rect.self_grow _ _
  rw [grow_scaled]
  exact Rect.self_grow _ _

theorem shoulder_bits_grow_fixed_ports {ρ:Type*}{N:ℕ}(D:Rect)(cent:ρ→ Site)(d r:ℕ)
    {D':Rect}{e n:ℕ}(gap:2*e<n)(thin:D'.inside ((Frame.scaleRect D n).grow e))
    (j:ρ)(i:Port ρ N):
    let cc:=fun p=>magnify n (cent p)
    let V:=Rect.box (cc j) (2*(n*d))
    outsideBit V (Frame.scaleRect D n) cc (n*d) (n*r) i→ outsideBit V D' cc (n*d) (n*r) i:=by
  dsimp only
  rw [room_box_scaled]
  intro old
  have sm:outsideBit (Rect.box (cent j) (2*d)) D cent d r i:=
    (outside_bank_scaled _ _ _ _ _ _ (by omega:0<n)).mp old
  exact outside_kept_through_growth _ _ _ _ _ _ (by omega) (Rect.inside_sub thin) sm

theorem actual_side_grows {ρ:Type*}(D:Rect)(cent:ρ→ Site)(d:ℕ){D':Rect}{e n:ℕ}(gap:2*e<n)
    (thin:D'.inside ((Frame.scaleRect D n).grow e))(j:ρ)(s:Side):
    let V:=Rect.box (magnify n (cent j)) (2*(n*d))
    openSide V (Frame.scaleRect D n) s→ openSide V D' s:=by
  dsimp only
  rw [room_box_scaled]
  intro old
  exact side_kept_through_growth _ _ (by omega) thin s ((side_active_scaled _ _ (by omega:0<n) s).mp old)

theorem true_exposed_gap {ρ:Type*}{N:ℕ}{D D':Rect}{cent:ρ→ Site}{d r h:ℕ}
    (wide:D.inside D')(i:Port ρ N)(s t:Side)(inside:interiorGate D cent d r h i)
    {x y:Site}(a:x∈(bankPiece cent d r i s).sites)(b:y∈(boardSide D' t).sites):
    h+2≤r+latticeDist x y:=by
  let c:=vertexCenter cent d r i
  have inc:boxAround c (h+2)⊆D'.sites:=inside.trans (Rect.inside_sub wide)
  obtain ⟨lx,hx,ly,hy⟩:=(box_contained D' c (h+2)).mp inc
  have bounds:x∈boxAround c r:=(on_bank_piece cent d r i s a).2.2
  change max (x.1-c.1).natAbs (x.2-c.2).natAbs≤r at bounds
  change h+2≤r+max (y.1-x.1).natAbs (y.2-x.2).natAbs
  obtain ⟨axis,sign⟩:=t
  cases axis <;> cases sign <;> simp [boardSide,Rect.sites] at b <;> omega

#print axioms clear_grows_fixed_ports
#print axioms shoulder_bits_grow_fixed_ports
#print axioms actual_side_grows
#print axioms true_exposed_gap
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

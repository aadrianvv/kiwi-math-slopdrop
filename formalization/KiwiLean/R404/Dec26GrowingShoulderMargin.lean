import KiwiLean.R404.Dec26GrowingCoordinateMargin
import KiwiLean.R404.Dec26OrdinaryLegPrices
/-! Genuine exterior contacts have a strict arithmetic buffer after
dilation. In particular a shrinking band of formerly exterior sites
cannot destroy a board-side switch at a nonempty macroscopic port.
Only an actual path to a displaced shoulder needs an arm charge. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

theorem side_kept_through_growth (V D:Rect){D':Rect}{e n:ℕ}(gap:e<n)
    (thin:D'.inside ((Frame.scaleRect D n).grow e))(s:Side)(yes:openSide V D s):
    openSide (Frame.scaleRect V n) D' s:=by
  have p:0<(n:ℤ):=by exact_mod_cast (show 0<n by omega)
  have cut:(e:ℤ)<(n:ℤ):=by exact_mod_cast gap
  have move {a b:ℤ}(h:a<b):a*n+(e:ℤ)<b*n:=by
    have le:=mul_le_mul_of_nonneg_right (show a+1≤b by omega) p.le
    rw [add_mul,one_mul] at le
    omega
  obtain ⟨xl,xh,yl,yh⟩:=thin
  change D.xlo*(n:ℤ)-e≤D'.xlo at xl
  change D'.xhi≤D.xhi*(n:ℤ)+e at xh
  change D.ylo*(n:ℤ)-e≤D'.ylo at yl
  change D'.yhi≤D.yhi*(n:ℤ)+e at yh
  obtain ⟨dir,sgn⟩:=s
  cases dir <;> cases sgn
  · have :=move (show V.xlo<D.xlo from yes)
    change V.xlo*(n:ℤ)<D'.xlo
    omega
  · have :=move (show D.xhi<V.xhi from yes)
    change D'.xhi<V.xhi*(n:ℤ)
    omega
  · have :=move (show V.ylo<D.ylo from yes)
    change V.ylo*(n:ℤ)<D'.ylo
    omega
  have :=move (show D.yhi<V.yhi from yes)
  change D'.yhi<V.yhi*(n:ℤ)
  omega

theorem outside_kept_through_growth {ρ:Type*}{N:ℕ}(V D:Rect)(cent:ρ→Site)(d r:ℕ)(i:Port ρ N)
    {D':Rect}{e n:ℕ}(gap:e<n)(thin:D'.sites⊆((Frame.scaleRect D n).grow e).sites)
    (old:outsideBit V D cent d r i):outsideBit (Frame.scaleRect V n) D' (fun j=>magnify n (cent j)) (n*d) (n*r) i:=by
  obtain ⟨s,meets⟩:=(outside_bank_four ..).mp old
  obtain ⟨z,inX,out⟩:=(outside_rect ..).mpr meets
  rw [meetRects_sites] at inX
  refine ⟨magnify n z,?_,magnify_inside_rect V inX.2,fun mem=>magnify_outside_thin gap _ out (thin mem)⟩
  apply (bank_is_four ..).mpr
  refine ⟨s,?_⟩
  rw [bankpiece_scaled]
  exact magnify_inside_rect _ inX.1

theorem shoulder_moves_within (V D D':Rect)(s:Side)(r:ℕ)(oldIn:D.inside D')
    (thin:D'.inside (D.grow r))(stays:openSide V D' s):
    (meetRects (boardSide D s) (meetRects V D)).sites ⊆
      ((meetRects (boardSide D' s) (meetRects V D')).grow r).sites:=by
  obtain ⟨xl,xh,yl,yh⟩:=oldIn
  obtain ⟨bx,ex,byy,ey⟩:=thin
  change D.xlo-(r:ℤ)≤D'.xlo at bx
  change D'.xhi≤D.xhi+(r:ℤ) at ex
  change D.ylo-(r:ℤ)≤D'.ylo at byy
  change D'.yhi≤D.yhi+(r:ℤ) at ey
  intro z old
  obtain ⟨dir,sgn⟩:=s
  cases dir <;> cases sgn <;> dsimp [Rect.sites,meetRects,boardSide,openSide,Rect.grow] at old stays ⊢ <;> omega

#print axioms side_kept_through_growth
#print axioms outside_kept_through_growth
#print axioms shoulder_moves_within
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

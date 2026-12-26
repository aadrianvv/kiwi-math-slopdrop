import KiwiLean.R404.Dec26GenuineGrowingShoulder
/-! An active original shoulder does not merely land in the grow of
a possibly empty new port. Sliding in its normal direction gives an
ACTUAL point of the new clipped shoulder with unchanged tangential
coordinate. This matters at corners and for singleton ports. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def slideTo (D:Rect)(s:Side)(z:Site):Site:=
 match s with
 | (false,false) => (D.xlo,z.2)
 | (false,true) => (D.xhi,z.2)
 | (true,false) => (z.1,D.ylo)
 | (true,true) => (z.1,D.yhi)

theorem true_partner_on_shifted_wall (V D D':Rect)(s:Side)(e:ℕ)(wide:D.inside D')
    (thin:D'.inside (D.grow e))(act:openSide V D' s){z:Site}
    (old:z∈(meetRects (boardSide D s) (meetRects V D)).sites):
    slideTo D' s z∈(meetRects (boardSide D' s) (meetRects V D')).sites ∧ latticeDist z (slideTo D' s z)≤e:=by
  obtain ⟨xl,xh,yl,yh⟩:=wide
  obtain ⟨bx,ex,byy,ey⟩:=thin
  change D.xlo-(e:ℤ)≤D'.xlo at bx
  change D'.xhi≤D.xhi+(e:ℤ) at ex
  change D.ylo-(e:ℤ)≤D'.ylo at byy
  change D'.yhi≤D.yhi+(e:ℤ) at ey
  change _ ∧ max ((slideTo D' s z).1-z.1).natAbs ((slideTo D' s z).2-z.2).natAbs≤e
  obtain ⟨dir,sgn⟩:=s
  cases dir <;> cases sgn <;> dsimp [slideTo,latticeDist,Rect.sites,meetRects,boardSide,openSide] at old act ⊢ <;> omega

theorem actual_new_shoulder_nonempty (V D D' A:Rect)(s:Side)(e:ℕ)(wide:D.inside D')
    (thin:D'.inside (D.grow e))(act:openSide V D' s){b:Bool}{ω:Config}
    (old:SingleMove.linkRead (meetRects V D) A (boardSide D s) b ω):
    (meetRects A (meetRects V D')).sites.Nonempty ∧
      (meetRects (boardSide D' s) (meetRects V D')).sites.Nonempty:=by
  obtain ⟨x,mem,y,w,path⟩:=(clip_link ..).mp old
  have yes:=true_partner_on_shifted_wall V D D' s e wide thin act w
  refine ⟨⟨x,?_⟩,⟨_,yes.1⟩⟩
  rw [meetRects_sites] at mem ⊢
  exact ⟨mem.1,clip_room_monotone V D D' wide mem.2⟩

#print axioms true_partner_on_shifted_wall
#print axioms actual_new_shoulder_nonempty
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

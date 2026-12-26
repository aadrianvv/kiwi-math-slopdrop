import KiwiLean.R404.Dec26GrowingObservationRoom
import KiwiLean.R404.Dec26GrowingShoulderMargin
import KiwiLean.R404.Dec26PrimitiveSegmentRooms
import KiwiLean.R404.Dec26ActiveShoulder
/-! Genuine ordinary single-colour observations inside one chart survive
a thin outward displacement of the board. Gate-to-gate bits need no
error at all. For a live gate-to-shoulder bit the sole error is the
usual two-aperture event on the LARGER clipped integer room. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

theorem clip_room_monotone (V D D':Rect)(h:D.inside D'):
    (meetRects V D).sites⊆(meetRects V D').sites:=by
  simp only [meetRects_sites]
  exact fun _ z=>⟨z.1,Rect.inside_sub h z.2⟩

theorem raw_domain_mono {D D' A B:Rect}{b:Bool}{ω:Config}(room:D.sites⊆D'.sites)
    (old:SingleMove.linkRead D A B b ω):SingleMove.linkRead D' A B b ω:=by
  obtain ⟨x,xa,y,yb,w⟩:=old
  have inc:D.sites∩{z|ω z=b}⊆D'.sites∩{z|ω z=b}:=fun _ z=>⟨room z.1,z.2⟩
  exact ⟨x,xa,y,yb,w.mono inc⟩

theorem genuine_moving_shoulder (V D D' A:Rect)(s:Side)(e:ℕ)
    (w:D.inside D')(thin:D'.inside (D.grow e))(act:openSide V D' s)
    {ω:Config}{b:Bool}
    (clean:ω∉SingleMove.charge (meetRects V D') (meetRects A (meetRects V D'))
      (meetRects (boardSide D' s) (meetRects V D')) e)
    (old:SingleMove.linkRead (meetRects V D) A (boardSide D s) b ω):
    SingleMove.linkRead (meetRects V D') A (boardSide D' s) b ω:=by
  have room:=clip_room_monotone V D D' w
  have start:(meetRects A (meetRects V D)).sites⊆((meetRects A (meetRects V D')).grow e).sites:=by
    intro z h
    rw [meetRects_sites] at h
    apply Rect.self_grow
    rw [meetRects_sites]
    exact ⟨h.1,room h.2⟩
  apply (clip_link ..).mpr
  exact SingleMove.enlarge_both_terminals room start (shoulder_moves_within V D D' s e w thin act)
    clean ((clip_link ..).mp old)

def shoulderCharge {ρ:Type*}{N:ℕ}(D:Rect)(cent:ρ→Site)(d r e:ℕ)(v:Atom ρ N):Set Config:=
  match v.2.1 with
  | none => ∅
  | some _ =>
    let B:=atomBoard D cent d v
    let A:=atomPorts D cent d r v
    SingleMove.charge B (meetRects A.1 B) (meetRects A.2 B) e

theorem observed_grows_on_larger_board {ρ:Type*}{N:ℕ}(D D':Rect)(cent:ρ→Site)(d r e:ℕ)
    (w:D.inside D')(thin:D'.inside (D.grow e))(v:Atom ρ N)
    (live:activeShoulder D' cent d v){ω:Config}(clean:ω∉shoulderCharge D' cent d r e v)
    (old:observed D cent d r ω v):observed D' cent d r ω v:=by
  obtain ⟨j,f,s,t⟩:=v
  let V:=Rect.box (cent j.1) (2*d)
  cases f with
  | none => exact raw_domain_mono (clip_room_monotone V D D' w) old
  | some b =>
    cases b
    · exact genuine_moving_shoulder V D D' (bankPiece cent d r j.2.1 s) t e w thin live clean old
    exact genuine_moving_shoulder V D D' (bankPiece cent d r j.2.2 s) t e w thin live clean old

#print axioms genuine_moving_shoulder
#print axioms observed_grows_on_larger_board
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

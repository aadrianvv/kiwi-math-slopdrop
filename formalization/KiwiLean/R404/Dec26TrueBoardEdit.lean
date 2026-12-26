import KiwiLean.R404.Dec26GrowingObstruction
import KiwiLean.R404.Dec26GenuineGrowingShoulder
/-! Genuine one-sided board change for FIXED terminal rectangles.
On the original product sample the new board cannot make a new blue
path except on three old mesh errors (regular, transverse, original
terminal) or one of the enlarged-board shoulder events. Only actually
queried shoulders are charged, never empty/inactive ones. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory GPSPlane.Cutoff.Moment.Seam
open scoped Classical BigOperators
noncomputable section

def movingShoulderLoss {ρ:Type*}{N:ℕ}(D D':Rect)(cent:ρ→ Site)(d r h e:ℕ)(v:Atom ρ N):Set Config:=
 {ω|canRead D cent d r h v ∧ activeShoulder D cent d v ∧ observed D cent d r ω v ∧ ω∈shoulderCharge D' cent d r e v}

theorem board_edit_bad_events {ρ:Type*}[Fintype ρ][Nonempty ρ]{D P Q D':Rect}
    {cent:ρ→ Site}{x y:Site}{N d r h k b R e:ℕ}(L:Layout D P Q cent x y N d r h k b R)
    (wide:D.inside D')(thin:D'.inside (D.grow e))
    (clear:∀j,let V:=Rect.box (cent j) (2*d);
      clearRoom V D P Q (midWidth k r h)→ clearRoom V D' P Q (midWidth k r h))
    (outside:∀j (i:Port ρ N),let V:=Rect.box (cent j) (2*d);
      outsideBit V D cent d r i→ outsideBit V D' cent d r i)
    (side:∀j s,let V:=Rect.box (cent j) (2*d);openSide V D s→ openSide V D' s):
    {ω|¬(SingleMove.linkRead D P Q false ω↔SingleMove.linkRead D' P Q false ω)}⊆
      ((SingleMove.charge D P Q R ∪ ⋃i:Port ρ N,gateLoss (vertexCenter cent d r i) r h) ∪
        ⋃i:ρ×CornerIndex,cornerLoss (panelCorners D cent d i) (r+(h+2)) b) ∪
        ⋃v:Atom ρ N,movingShoulderLoss D D' cent d r h e v:=by
  intro ω bad
  by_contra safe
  have clean:ω∉SingleMove.charge D P Q R:=fun z=>safe (.inl (.inl (.inl z)))
  have reg (i:Port ρ N):¬regularObstruction ω (vertexCenter cent d r i) r h:=
    fun z=>safe (.inl (.inl (.inr (mem_iUnion.mpr ⟨i,z⟩))))
  have corners:CornerClear (openSites ω) (fun v=>boxAround (panelCorners D cent d v) (r+(h+2)))
      (fun v=>boxAround (panelCorners D cent d v) b):=
    fun i z=>safe (.inl (.inr (mem_iUnion.mpr ⟨i,z⟩)))
  have grow (v:Atom ρ N)(can:canRead D cent d r h v)(act:activeShoulder D cent d v):
      observed D cent d r ω v→ observed D' cent d r ω v:=by
    have act':activeShoulder D' cent d v:=by
      obtain ⟨leg,mode,s,t⟩:=v
      cases mode
      · trivial
      exact side _ t act
    intro hit
    exact observed_grows_on_larger_board D D' cent d r e wide thin v act'
      (fun z=>safe (.inr (mem_iUnion.mpr ⟨v,can,act,hit,z⟩))) hit
  have pin (U:Rect)(u:U.inside D):U.inside D':=
    ⟨wide.1.trans u.1,u.2.1.trans wide.2.1,wide.2.2.1.trans u.2.2.1,u.2.2.2.trans wide.2.2.2⟩
  have hx:x∈core D' P k:=⟨L.anchor.1.1,Rect.inside_sub wide L.anchor.1.2⟩
  have hy:y∈core D' Q k:=⟨L.anchor.2.1,Rect.inside_sub wide L.anchor.2.2⟩
  apply bad
  constructor
  · exact raw_domain_mono (Rect.inside_sub wide)
  intro got
  by_contra no
  exact no_dark_through_larger_room L wide (pin _ L.terminal.1) (pin _ L.terminal.2) hx hy
    clear outside side clean reg corners grow no got

#print axioms board_edit_bad_events
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

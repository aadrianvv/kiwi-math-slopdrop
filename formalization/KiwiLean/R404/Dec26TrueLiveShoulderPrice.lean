import KiwiLean.R404.Dec26TrueBoardEdit
import KiwiLean.R404.Dec26PhysicalWallPartner
import KiwiLean.R404.Dec26TrueGrowingFlags
/-! An active moving shoulder is priced by one ordinary sharp-terminal
event in a single enlarged rectangle. Nonemptiness, room clipping,
the physical separation and both spans are certified, including a
terminal clipped to one vertex. No fee for a nonexistent read. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def integerSpan (A:Rect)(w:ℕ):Prop:=
 A.xhi-A.xlo≤(w:ℤ) ∧ A.yhi-A.ylo≤(w:ℤ)

def boundedPortFee (μ:Measure Config)(w n e:ℕ)(v:ℝ):Prop:=
 ∀B A Z:Rect,A.inside B → Z.inside B → A.sites.Nonempty → Z.sites.Nonempty →
 integerSpan A w → integerSpan Z w → (∀x∈A.sites,∀y∈Z.sites,n≤latticeDist x y) →
 μ.real (SingleMove.charge B A Z e)<v

private theorem clipped_span (A D:Rect)(z:Site)(d:ℕ):
    integerSpan (meetRects A (meetRects (Rect.box z (2*d)) D)) (4*d):=by
  dsimp only [integerSpan,meetRects,Rect.box]
  push_cast
  omega

theorem live_shoulder_price {ρ:Type*}{N:ℕ}(D D':Rect)(cent:ρ→ Site)
    (d r h e n:ℕ)(v:Atom ρ N)(μ:Measure Config)[IsFiniteMeasure μ]{δ:ℝ}(dp:0<δ)
    (wide:D.inside D')(thin:D'.inside (D.grow e))(gap:n+r≤h+2)
    (active:activeShoulder D cent d v → activeShoulder D' cent d v)
    (price:boundedPortFee μ (4*d) n e δ):
    μ.real (movingShoulderLoss D D' cent d r h e v)<δ:=by
  by_cases occurs:(movingShoulderLoss D D' cent d r h e v).Nonempty
  · obtain ⟨ω,ok⟩:=occurs
    obtain ⟨⟨j,i,l⟩,mode,s,t⟩:=v
    obtain ⟨can,act,hit,charged⟩:=ok
    have pay (a:Port ρ N)(inner:interiorGate D cent d r h a)
        (old:SingleMove.linkRead (meetRects (Rect.box (cent j) (2*d)) D)
          (bankPiece cent d r a s) (boardSide D t) true ω)
        (live:openSide (Rect.box (cent j) (2*d)) D' t):
        let B:=meetRects (Rect.box (cent j) (2*d)) D'
        let A:=meetRects (bankPiece cent d r a s) B
        let Z:=meetRects (boardSide D' t) B
        μ.real (SingleMove.charge B A Z e)<δ:=by
      obtain ⟨ah,zh⟩:=actual_new_shoulder_nonempty _ _ _ _ _ _ wide thin live old
      dsimp only
      refine price _ _ _ (clipped_inside ..) (clipped_inside ..) ah zh (clipped_span ..) (clipped_span ..) ?_
      intro x ax y zy
      rw [meetRects_sites] at ax zy
      have:=true_exposed_gap wide a s t inner ax.1 zy.1
      omega
    apply (measureReal_mono (μ:=μ) (fun u z=>z.2.2.2 :
      movingShoulderLoss D D' cent d r h e ((j,i,l),mode,s,t)⊆
        shoulderCharge D' cent d r e ((j,i,l),mode,s,t))).trans_lt
    cases mode with
    | none => exact False.elim charged
    | some b =>
      cases b
      · exact pay i can.2 hit (active act)
      exact pay l can.2 hit (active act)
  rw [Set.not_nonempty_iff_eq_empty.mp occurs]
  simpa only [measureReal_empty] using dp

#print axioms live_shoulder_price
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

import KiwiLean.R404.Dec26PhysicalAtlasSound
import KiwiLean.R404.Dec26SolidHoles
/-! An actual negative two-terminal read (no condition on whether either
terminal lies on a wall) is a fixed positive white-road programme outside
one genuine sharp-aperture error, true regular-gate errors, and a finite
list of genuine corner arm events. All are on the *same* original sample. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory GPSPlane.Cutoff.Moment.Seam
open scoped Classical BigOperators
noncomputable section

def midWidth (k r h:ℕ):ℕ:=k+(r+(h+1))
def hardWidth (k r h d:ℕ):ℕ:=midWidth k r h+4*d

structure Layout {ρ:Type*}(D P Q:Rect)(cent:ρ→Site)(x y:Site)(N d r h k b R:ℕ):Prop where
  positive:0<N ∧ 0<d ∧ 0<r
  mesh:4*d<N*r ∧ r≤h+1 ∧ r+(h+2)+b≤d ∧ r+(h+1)+1<d
  span:4*(d:ℤ)<D.xhi-D.xlo ∧ 4*(d:ℤ)<D.yhi-D.ylo
  terminal:P.inside D ∧ Q.inside D
  anchor:x∈core D P k ∧ y∈core D Q k
  deep:(Rect.box x (4*d)).sites⊆core D P (hardWidth k r h d) ∧
    (Rect.box y (4*d)).sites⊆core D Q (hardWidth k r h d)
  aperture:hardWidth k r h d<R
  separated:Disjoint (core D P (hardWidth k r h d)) (core D Q (hardWidth k r h d))
  notAdjacent:∀a∈core D P (hardWidth k r h d),∀b'∈core D Q (hardWidth k r h d),¬adjacent a b'
  transverse:∀j,Transverse D (cent j) d (h+2)
  covers:∀u∈(D.grow 1).sites,4*d<latticeDist u x → 4*d<latticeDist u y → ∃j,u∈boxAround (cent j) d
  rooms:∀s,x∉(Rect.box (cent s) (2*d)).sites ∧ y∉(Rect.box (cent s) (2*d)).sites
  gates:∀i:Port ρ N,x∉(Rect.box (vertexCenter cent d r i) (h+1)).sites ∧
    y∉(Rect.box (vertexCenter cent d r i) (h+1)).sites

private theorem soft_sub_hard (D P:Rect)(k r h d:ℕ):
    core D P k⊆core D P (hardWidth k r h d):=by
  rintro z ⟨p,board⟩
  refine ⟨?_,board⟩
  have n:latticeDist z z≤(r+(h+1))+4*d:=by rw [latticeDist_self];omega
  simpa only [hardWidth,midWidth,Nat.add_assoc] using grow_from_neighbor P n p

theorem actual_sharp_read {ρ:Type*}[Fintype ρ][Nonempty ρ]
    {D P Q:Rect}{cent:ρ→Site}{x y:Site}{N d r h k b R:ℕ}(L:Layout D P Q cent x y N d r h k b R)
    {ω:Config}(clean:ω∉SingleMove.charge D P Q R)
    (regular:∀i:Port ρ N,¬regularObstruction ω (vertexCenter cent d r i) r h)
    (corners:CornerClear (openSites ω) (fun v=>boxAround (panelCorners D cent d v) (r+(h+2)))
      (fun v=>boxAround (panelCorners D cent d v) b)):
    (¬SingleMove.linkRead D P Q false ω) ↔
      (wallAtlas D cent N d r h).ordinaryVote D P Q (midWidth k r h) ω x y:=by
  obtain ⟨np,dp,rp⟩:=L.positive
  obtain ⟨count,small,sc,gap⟩:=L.mesh
  have softK:k<R:=by have bound:=L.aperture;dsimp [hardWidth,midWidth] at bound;omega
  have sP:=soft_sub_hard D P k r h d
  have sQ:=soft_sub_hard D Q k r h d
  have soft:=wired_agrees L.terminal.1 L.terminal.2 softK (L.separated.mono sP sQ)
    (fun a ha z hz=>L.notAdjacent a (sP ha) z (sQ hz)) clean false
  have hard:=wired_agrees L.terminal.1 L.terminal.2 L.aperture L.separated L.notAdjacent clean false
  constructor
  · intro no
    apply filtered_contour_complete D P Q cent ω x y (midWidth k r h) d r h N b np dp rp count small sc
      L.span.1 L.span.2 L.transverse L.deep.1 L.deep.2 L.covers (fun s=>(L.rooms s).1) (fun s=>(L.rooms s).2)
      (fun i=>(L.gates i).1) (fun i=>(L.gates i).2) corners
    exact fun w=>no (hard.mp w)
  intro vote
  have sizes:=L.span
  have never:=physical_atlas_sound D P Q cent N d r h k ω x y L.anchor.1 L.anchor.2 small gap
    (by omega) (by omega) (fun s=>(L.rooms s).1) (fun s=>(L.rooms s).2)
    (fun i=>(L.gates i).1) (fun i=>(L.gates i).2) (fun i _=>regular i) vote
  exact fun link=>never (soft.mpr link)

#print axioms actual_sharp_read
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

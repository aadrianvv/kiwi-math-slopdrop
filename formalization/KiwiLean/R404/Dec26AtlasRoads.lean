import KiwiLean.R404.Dec26FiniteSheetPotential
import KiwiLean.R404.Dec26SignedOrbit
import KiwiLean.R404.RingWiredExterior

/-! A genuinely finite type of positive road tests. Each observed room
may join an entry seam only to a possible outgoing seam, or the reverse.
Every price reads the very same configuration. Reversal changes the signed
weight but not the field or the occurrence of a crossing. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def offset (A B:Rect)(x y:Site):ℤ:=
  if h:(A.sites∩B.sites).Nonempty then twoPhase A x y h.choose-twoPhase B x y h.choose else 0

theorem offset_at (A B:Rect)(x y:Site)(ax:x∉A.sites)(ay:y∉A.sites)(bx:x∉B.sites)(by':y∉B.sites)
    {z:Site}(mem:z∈A.sites∩B.sites):offset A B x y=twoPhase A x y z-twoPhase B x y z:=by
  have yes:(A.sites∩B.sites).Nonempty:=⟨z,mem⟩
  rw [offset,dite_eq_left yes]
  exact transition_constant A B x y ax ay bx by' yes.choose_spec mem

private theorem roomPhase_bounds (A:Rect)(x z:Site):0≤roomPhase A x z ∧ roomPhase A x z≤1:=by
  unfold roomPhase DartLoop.mark
  split_ifs <;> omega
theorem phase_bounds (A:Rect)(x y z:Site): -1≤twoPhase A x y z ∧ twoPhase A x y z≤1:=by
  have a:=roomPhase_bounds A x z
  have b:=roomPhase_bounds A y z
  unfold twoPhase
  omega
theorem offset_bounds (A B:Rect)(x y:Site): -2≤offset A B x y ∧ offset A B x y≤2:=by
  unfold offset
  split
  next h =>
    have a:=phase_bounds A x y h.choose
    have b:=phase_bounds B x y h.choose
    omega
  omega

theorem edge_phase {a b:Site}(e:adjacent a b)(D:Rect)(x y:Site)
    (dx:x∉D.sites)(dy:y∉D.sites)(ha:a∈D.sites)(hb:b∈D.sites):
    differentialRay x y a b = twoPhase D x y b-twoPhase D x y a:=by
  let ed:latticeWalkGraph.Adj a b:=e
  have inside:∀z∈ed.toWalk.support,z∈D.sites:=by
    rw [ed.support_toWalk]
    intro z hz
    simp at hz
    rcases hz with rfl|rfl <;> assumption
  have p:=signed_room_weight ed.toWalk D x y dx dy inside
  simpa [differenceScan,differentialRay,scan,SimpleGraph.Walk.darts] using p

structure Atlas (ρ ι:Type*) where
  room:ρ→Rect
  gate:ι→Rect
  patch:ι→Set Site
  source:ι→ρ
  target:ι→ρ

namespace Atlas
variable {ρ ι:Type*}(A:Atlas ρ ι)

abbrev Leg (ρ ι:Type*):=ρ×ι×ι

def legL (e:Leg ρ ι):ι:=e.2.1
def legR (e:Leg ρ ι):ι:=e.2.2
def legWeight (x y:Site)(e:Leg ρ ι):ℤ:=
  offset (A.room e.1) (A.gate e.2.2) x y-offset (A.room e.1) (A.gate e.2.1) x y

def legRead (S:Set Site)(e:Leg ρ ι):Prop:=
  ((A.target e.2.1=e.1 ∧ A.source e.2.2=e.1) ∨ (A.target e.2.2=e.1 ∧ A.source e.2.1=e.1)) ∧
  across (S∩(A.room e.1).sites) (A.patch e.2.1) (A.patch e.2.2)

def signedPositive (S:Set Site)(x y:Site):Prop:=
  loopVote (legL (ρ:=ρ) (ι:=ι)) legR (A.legWeight x y) (A.legRead S)

theorem reverse_roads (S:Set Site)(x y:Site):
    reversible legL legR (A.legWeight x y) (A.legRead S):=by
  rintro ⟨r,j,k⟩ ⟨direction,u,up,v,vp,path⟩
  refine ⟨(r,k,j),⟨direction.elim Or.inr Or.inl,v,vp,u,up,path.symm⟩,rfl,rfl,?_⟩
  unfold legWeight
  dsimp only
  omega

theorem no_vote_phase [Nonempty ι] (S:Set Site)(x y:Site)(no:¬A.signedPositive S x y):
    ∃V:ι→ℤ,∀i j,A.source j=A.target i→
      across (S∩(A.room (A.target i)).sites) (A.patch i) (A.patch j) →
      V j - V i = offset (A.room (A.target i)) (A.gate j) x y-offset (A.room (A.target i)) (A.gate i) x y:=by
  obtain ⟨v,hv⟩:=sheet_potential (A.reverse_roads S x y) no
  refine ⟨v,?_⟩
  intro i j eq road
  let e:Leg ρ ι:=(A.target i,i,j)
  have on:A.legRead S e:=⟨Or.inl ⟨rfl,eq⟩,road⟩
  have run:Sheet legL legR (A.legWeight x y) (A.legRead S) i j (0+A.legWeight x y e) :=
    Sheet.move e .start on
  simpa only [zero_add,legWeight,e] using (hv run).symm

#print axioms no_vote_phase
end Atlas
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles

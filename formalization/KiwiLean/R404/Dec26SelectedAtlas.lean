import KiwiLean.R404.Dec26ContourForcesAtlas
import KiwiLean.R404.Dec26HardSoftRooms
/-! Read the *same* finite programme both ways. Filtering a patch only
on the discarded portion of the witness creates no new obligations on
the rest of the infinite lattice. Every road in the forward signed
programme uses one ordinary physical rectangle, or just its exterior. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section
namespace Atlas
variable {ρ ι:Type*}(A:Atlas ρ ι)

def restrictPatch (valid:ι→Set Site):Atlas ρ ι:=
  {A with patch:=fun i=>A.patch i∩valid i}

theorem restrictSwitches (Z:Set Site)(valid:ι→Set Site)(sw:A.Switches Z)
    (all:∀u∈Z,∀i,u∈A.patch i→u∈valid i):
    (A.restrictPatch valid).Switches Z:=by
  intro s u v uz vz old leaves edge
  obtain ⟨i,src,m,uc,vc⟩:=sw s u v uz vz old leaves edge
  exact ⟨i,src,⟨m,all u uz i m⟩,uc,vc⟩

def feasible (e:Leg ρ ι):Prop:=
  (A.target e.2.1=e.1 ∧ A.source e.2.2=e.1) ∨ (A.target e.2.2=e.1 ∧ A.source e.2.1=e.1)

def ordinaryVote (D P Q:Rect)(k:ℕ)(ω:Config)(x y:Site):Prop :=
  loopVote legL legR (A.legWeight x y) (fun e:Leg ρ ι=>A.feasible e ∧
    across (panelSites (A.room e.1) D P Q k ω) (A.patch e.2.1) (A.patch e.2.2))

theorem ordinary_vote_of_hard [Fintype ι] [Nonempty ι]
    (D P Q:Rect)(k H:ℕ)(ω:Config)(Z:Set Site)(sub:Z⊆fullWhite D P Q (k+H) ω)
    (x y a:Site)(s:ρ)(start:a∈(A.room s).sites)
    (dx:∀s,(A.room s).xhi-(A.room s).xlo≤(H:ℤ))(dy:∀s,(A.room s).yhi-(A.room s).ylo≤(H:ℤ))
    (rx:∀s,x∉(A.room s).sites)(ry:∀s,y∉(A.room s).sites)
    (gx:∀i,x∉(A.gate i).sites)(gy:∀i,y∉(A.gate i).sites)(inc:∀i,A.patch i⊆(A.gate i).sites)
    (sw:A.Switches Z)(p:latticeWalkGraph.Walk a a)(read:∀z∈p.support,z∈Z)(winds:differenceScan p x y≠0):
    A.ordinaryVote D P Q k ω x y:=by
  have full:=A.signed_positive_of_contour _ Z sub x y a s start rx ry gx gy inc sw p read winds
  apply loopVote_positive _ full
  rintro ⟨u,i,j⟩ ⟨mask,a',ma,b,mb,path⟩
  refine ⟨mask,a',ma,b,mb,path.mono (fun z hz=>?_ )⟩
  exact hard_into_ordinary_room (A.room u) D P Q k H ω (dx u) (dy u) ⟨hz.2,hz.1⟩

#print axioms ordinary_vote_of_hard
end Atlas
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles


import KiwiLean.R404.Dec26MixedChartRecovery
import KiwiLean.R404.Dec26SelectedAtlas
/-! Full soundness of the ordinary positive programme for actual blue
*WIRING*, including ports that meet the boundary. All hypotheses except
the absence of regular gate obstructions are deterministic layout
conditions. No random four-arm hypothesis on a wired/erased field. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

theorem fullWhite_antitone (D P Q:Rect)(k j:ℕ)(ω:Config):
    fullWhite D P Q (k+j) ω ⊆ fullWhite D P Q k ω:=by
  rintro z (out|raw)
  · exact Or.inl out
  refine Or.inr ⟨raw.1,?_⟩
  have d:latticeDist z z≤j:=by rw [latticeDist_self];omega
  rintro (p|q)
  · exact raw.2 (Or.inl ⟨grow_from_neighbor P d p.1,p.2⟩)
  exact raw.2 (Or.inr ⟨grow_from_neighbor Q d q.1,q.2⟩)

namespace Atlas
variable {ρ ι:Type*}(A:Atlas ρ ι)
theorem no_wire_of_ordinary_vote (D P Q:Rect)(k r h:ℕ)(ω:Config)(x y:Site)
    (hx:x∈core D P k)(hy:y∈core D Q k)(sc:r≤h+1)
    (c:ι→Site)(gate:∀i,A.gate i=Rect.box (c i) (h+1))(patch:∀i,A.patch i⊆boxAround (c i) r)
    (rx:∀s,x∉(A.room s).sites)(ry:∀s,y∉(A.room s).sites)(gx:∀i,x∉(A.gate i).sites)(gy:∀i,y∉(A.gate i).sites)
    (apart:∀e:Leg ρ ι, A.feasible e→(A.patch e.2.1).Nonempty→(A.patch e.2.2).Nonempty→
      Disjoint (A.patch e.2.1) (boxAround (c e.2.2) (h+2)) ∧ Disjoint (A.patch e.2.2) (boxAround (c e.2.1) (h+2)))
    (split:∀i, (boxAround (c i) (h+2)⊆D.sites ∧ ¬regularObstruction ω (c i) r h) ∨
      (A.patch i⊆D.sitesᶜ ∧ (A.gate i).smallFor D)):
    A.ordinaryVote D P Q (k+(r+(h+1))) ω x y → ¬wireRead D P Q k false ω:=by
  intro votes
  apply whole_exterior_blocks_wire D P Q k hx hy ω
  let j:=r+(h+1)
  let S:=fullWhite D P Q (k+j) ω
  let T:=fullWhite D P Q k ω
  let U:=fun s=>panelSites (A.room s) D P Q (k+j) ω
  apply mixed_chart_recovery A S T (fullWhite_antitone D P Q k j ω) U _ x y D ω c r h sc
    gate patch rx ry gx gy A.feasible apart _ votes
  · intro s z m
    have old:=ordinary_room_into_soft (A.room s) D P Q (k+j) ω m
    exact ⟨old.2,old.1⟩
  intro i
  rcases split i with ⟨cap,check⟩|⟨pure,little⟩
  · refine Or.inl ⟨?_,?_,check⟩
    · rintro z ⟨out|white,near⟩
      · exact (out (cap near)).elim
      exact white.1
    intro a ap as z trial
    have near:=patch i ap
    have ins:a∈D.sites:=cap ((show latticeDist _ a≤r from near).trans (by omega))
    obtain out|white:=as
    · exact (out ins).elim
    exact cap_in_full_white D P Q ω ⟨ins,white.2⟩ near ⟨trial.2,trial.1⟩
  exact Or.inr ⟨(fun _ z=>pure z.1),little,fun _ z=>Or.inl z.2⟩

#print axioms no_wire_of_ordinary_vote
end Atlas
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles


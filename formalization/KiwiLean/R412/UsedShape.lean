import KiwiLean.R412.UsedRetain
import KiwiLean.R412.UsedMaximalRuns
import KiwiLean.R412.UsedSubdiagram

/-! The compressed used diagram has one edge per maximal live run.
The vertices are its used endpoints, not all original endpoints.
It embeds by literal directed incidence in the split of the original
base diagram retaining just the original vertices and run endpoints. -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
namespace Diagram.Split

variable {V E Y : Type*} {H : Diagram V E} (S : H.Split Y) (U : Finset S.Gap)

def RunEnd (x : Y) : Prop :=
  ∃ r : S.LiveRun U, x=S.diagram.src r.firstGap ∨ x=S.diagram.dst r.lastGap

def KeepCut (x : Y) : Prop :=
  (∃ v, S.vertex v=x) ∨ S.RunEnd U x

def cutSplit : H.Split {x // S.KeepCut U x} :=
  S.retain (S.KeepCut U) (fun v => .inl ⟨v,rfl⟩)

def runDiagram : Diagram {x // S.RunEnd U x} (S.LiveRun U) where
  src r := ⟨S.diagram.src r.firstGap,⟨r,.inl rfl⟩⟩
  dst r := ⟨S.diagram.dst r.lastGap,⟨r,.inr rfl⟩⟩

namespace LiveRun
variable {S U}

theorem lo_at (r : S.LiveRun U) :
    (S.path r.edge)[r.lo]'(by rw [S.path_length]; have := r.lo_bound;omega)
      = S.diagram.src r.firstGap := rfl

theorem hi_at (r : S.LiveRun U) :
    (S.path r.edge)[r.hi]'(by rw [S.path_length]; have := r.bound;omega)
      = S.diagram.dst r.lastGap := by
  have eq : r.hi-1+1=r.hi := by have := r.ordered;omega
  change _ = (S.path r.edge)[r.hi-1+1]'(by rw [S.path_length];have := r.last_bound;omega)
  simp only [eq]

theorem interior_not_kept (r : S.LiveRun U) (i : ℕ) (ip : r.lo < i) (iq : i < r.hi) :
    ¬ S.KeepCut U ((S.path r.edge)[i]'(by rw [S.path_length];have := r.bound;omega)) := by
  have ib : i≤(S.inner r.edge).length := by have := r.bound;omega
  have hg : i < (S.path r.edge).length := by rw [S.path_length];omega
  have hI : S.slice r.edge (i-1) i ((S.path r.edge)[i]'hg) :=
    (S.slice_path_iff ib hg).mpr ⟨rfl,by omega,le_rfl⟩
  have ends (R : S.LiveRun U) (j : ℕ) (hj : j < (S.path R.edge).length)
      (ex : (S.path r.edge)[i]=(S.path R.edge)[j]) (h : j=R.lo ∨ j=R.hi) : False := by
    have H := (S.slice_path_iff ib hj).mp (ex ▸ hI)
    have eq : j = i := by have := H.2.1;have := H.2.2;omega
    rcases LiveRun.self_or_ordered H.1 with same|hs|ht
    · subst R
      omega
    · have := R.ordered; omega
    · have := R.ordered; omega
  rintro (⟨v,hv⟩|⟨R,hR|hR⟩)
  · exact S.vertex_not_slice r.edge (i-1) i v (hv.symm ▸ hI)
  · exact ends R R.lo _ (hR.trans R.lo_at.symm) (.inl rfl)
  · exact ends R R.hi _ (hR.trans R.hi_at.symm) (.inr rfl)

theorem cut_gap_exists (r : S.LiveRun U) :
    ∃ (g : (S.cutSplit U).Gap),
      g.1=r.edge ∧ g.2.val=CutList.rank (fun x => decide (S.KeepCut U x)) (S.path r.edge) r.lo ∧
      ((S.cutSplit U).diagram.src g).val=S.diagram.src r.firstGap ∧
      ((S.cutSplit U).diagram.dst g).val=S.diagram.dst r.lastGap := by
  have hb : r.hi<(S.path r.edge).length := by rw [S.path_length]; have := r.bound;omega
  obtain ⟨g,he,hr,hs,ht⟩ := S.retain_pair (S.KeepCut U) (fun v => .inl ⟨v,rfl⟩) r.edge
    (r.ordered.trans hb) hb r.ordered
    (.inr ⟨r,.inl r.lo_at⟩) (.inr ⟨r,.inr r.hi_at⟩)
    (fun i _ lo hi => r.interior_not_kept i lo hi)
  exact ⟨g,he,hr,hs.trans r.lo_at,ht.trans r.hi_at⟩

def cutGap (r : S.LiveRun U) : (S.cutSplit U).Gap := r.cut_gap_exists.choose

theorem cutGap_spec (r : S.LiveRun U) :
    r.cutGap.1=r.edge ∧
      r.cutGap.2.val=CutList.rank (fun x => decide (S.KeepCut U x)) (S.path r.edge) r.lo ∧
      ((S.cutSplit U).diagram.src r.cutGap).val=S.diagram.src r.firstGap ∧
      ((S.cutSplit U).diagram.dst r.cutGap).val=S.diagram.dst r.lastGap :=
  r.cut_gap_exists.choose_spec

theorem cutGap_injective : Function.Injective (fun r : S.LiveRun U => r.cutGap) := by
  intro A B he
  have ee : A.edge=B.edge := A.cutGap_spec.1.symm.trans ((congrArg Sigma.fst he).trans B.cutGap_spec.1)
  have he' := congrArg (fun g : (S.cutSplit U).Gap => g.2.val) he
  rw [A.cutGap_spec.2.1,B.cutGap_spec.2.1,←ee] at he'
  have impossible {R T : S.LiveRun U} (_e : R.edge=T.edge) (lt : R.hi<T.lo)
      (eq : CutList.rank (fun x => decide (S.KeepCut U x)) (S.path R.edge) R.lo =
        CutList.rank (fun x => decide (S.KeepCut U x)) (S.path R.edge) T.lo) : False := by
    have b : R.lo < (S.path R.edge).length := by rw [S.path_length];have := R.lo_bound;omega
    have loLt : R.lo<T.lo := R.ordered.trans lt
    have P : decide (S.KeepCut U (S.path R.edge)[R.lo]) :=
      decide_eq_true (.inr ⟨R,.inl R.lo_at⟩)
    exact (ne_of_lt (CutList.rank_lt _ _ b loLt P)) eq
  rcases LiveRun.self_or_ordered ee with same|lt|lt
  · exact same
  · exact (impossible ee lt he').elim
  · rw [ee] at he'
    exact (impossible ee.symm lt he'.symm).elim

end LiveRun

def runEmbedding : (S.runDiagram U).IncidenceEmbedding (S.cutSplit U).diagram where
  vertex := ⟨fun x => ⟨x.val,.inr x.property⟩,fun _ _ h => Subtype.ext (congrArg (fun z : {x // S.KeepCut U x} => z.val) h)⟩
  edge := ⟨LiveRun.cutGap,LiveRun.cutGap_injective⟩
  src r := Subtype.ext r.cutGap_spec.2.2.1.symm
  dst r := Subtype.ext r.cutGap_spec.2.2.2.symm

def endVertex : S.LiveRun U × Bool → {x // S.RunEnd U x}
  | (r,false) => (S.runDiagram U).src r
  | (r,true) => (S.runDiagram U).dst r

theorem endVertex_surjective : Function.Surjective (S.endVertex U) := by
  intro x
  rcases x.property with ⟨r,h|h⟩
  · exact ⟨(r,false),Subtype.ext h.symm⟩
  · exact ⟨(r,true),Subtype.ext h.symm⟩

instance [Fintype E] : Fintype {x // S.RunEnd U x} :=
  Fintype.ofSurjective (S.endVertex U) (S.endVertex_surjective U)

def cutVertex : V ⊕ (S.LiveRun U × Bool) → {x // S.KeepCut U x}
  | .inl v => (S.cutSplit U).vertex v
  | .inr x => (S.runEmbedding U).vertex (S.endVertex U x)

theorem cutVertex_surjective : Function.Surjective (S.cutVertex U) := by
  intro x
  rcases x.property with ⟨v,h⟩|hp
  · exact ⟨.inl v,Subtype.ext h⟩
  · obtain ⟨y,hy⟩ := S.endVertex_surjective U ⟨x.val,hp⟩
    exact ⟨.inr y,Subtype.ext (congrArg (fun z : {x // S.RunEnd U x} => z.val) hy)⟩

instance [Fintype V] [Fintype E] : Fintype {x // S.KeepCut U x} :=
  Fintype.ofSurjective (S.cutVertex U) (S.cutVertex_surjective U)

theorem run_size [Fintype V] [Fintype E]
    (conn : ∀ g∈U, ∀ h∈U, S.diagram.Linked U (S.diagram.src g) (S.diagram.src h)) :
    Fintype.card {x // S.RunEnd U x} + 3*Fintype.card (S.LiveRun U) ≤
      100*(1+Fintype.card V+Fintype.card E)^2 := by
  have hc := Fintype.card_le_of_surjective (S.endVertex U) (S.endVertex_surjective U)
  rw [Fintype.card_prod,Fintype.card_bool] at hc
  have hr := S.runs_card_le conn
  have h := Nat.le_self_pow (n:=2) (by decide) (1+Fintype.card V+Fintype.card E)
  omega

#print axioms runEmbedding
#print axioms run_size

end Diagram.Split
end KiwiLean.R412.Routing


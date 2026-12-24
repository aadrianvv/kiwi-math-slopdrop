import KiwiLean.R412.ProjectedTracks

/-!
# R412: the geodesic of the actual assigned edge

A point is within the coverage distance of some track in its
incident star. If this is another long edge, the remote test would
force the point into the strict interior of that other edge.
Hence one may move to its gate, through the common short cluster,
and then onto the desired track. The argument uses only finite
observable tests and works equally for a shared junction.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {C : R.Catalogue} (A : C.Axes)
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} (D : C.Choice T H W σ) {l : L} {x y : X}
  {N : C.Junctions} (P : R.Tracks) (U : R.Pins) {e : E}

namespace Catalogue.Junctions

theorem display_member (hx : (N.table D).onEdge e x) :
    R.plan.incident x e ∧ D.display e x = (N.table D).pos e x := by
  by_cases hh : ∃ f, N.onPort f x
  · have hp : N.onPort e x := by
      change (if ∃ f, N.onPort f x then N.onPort e x else C.edge (D.pick x) = e) at hx
      rwa [ite_eq_left hh] at hx
    refine ⟨?_,(N.display_port D hp).trans (N.port D hp).2.symm⟩
    obtain ⟨c,v,hv,rfl,f,_,rfl⟩ := hp
    exact (C.panel c).S.active _ (N.tag c v hv) f
  obtain rfl := (N.single D hh _).1.mp hx
  exact ⟨(C.panel (D.pick x).1).S.active _ (D.tag x) _,(D.display_self x).trans
    (N.single D hh _).2.symm⟩

include A U

theorem no_other_remote (a : D.Compatible (N.table D))
    (hx : (N.table D).onEdge e x) (hl : R.atlas.graph.src l = R.atlas.tag x)
    (hne : R.plan.long l ≠ e) : ¬R.remote l x := by
  intro hr
  obtain ⟨he,_,h⟩ := A.remote_display D U hl hr
  have hh := a.member x
  rw [he] at hh
  rw [(display_member D hh).2] at h
  rcases (N.table D).shared _ _ _ hne hh hx with hz|hz
  · exact h.1.ne hz.symm
  exact h.2.ne hz

omit [Fintype E] in
theorem track_gate (he : R.plan.incident x e) :
    ∃ u ∈ (P.walk e).support, R.aux u ∧ R.atlas.tag u = R.atlas.tag x := by
  rcases he with he|⟨l,hl,rfl⟩
  · exact ⟨_,(P.walk e).start_mem_support,P.start _ _ he⟩
  have ht := (mem_filter.mp hl).2
  have he := A.gate_ends l
  refine ⟨R.atlas.gate l,?_,U.gate l,(R.atlas.gate_tag _).trans ht⟩
  rcases he with ⟨h,_⟩|⟨h,_⟩
  · rw [← h]
    exact (P.walk _).start_mem_support
  rw [← h]
  exact (P.walk _).end_mem_support

theorem near_gate (a : D.Compatible (N.table D)) (hx : (N.table D).onEdge e x)
    {f : E} (hf : R.plan.incident x f) (hn : f ≠ e)
    (z : X) (hz : z ∈ (P.walk f).support) (hd : gd R.graph x z ≤ 5*R.D) :
    ∃ u, R.aux u ∧ R.atlas.tag u = R.atlas.tag x ∧ gd R.graph x u ≤ 10010*R.D := by
  have hb : (0:ℝ) ≤ R.D := by positivity
  rcases hf with hf|⟨l,hl,rfl⟩
  · refine ⟨_,(P.start _ _ hf).1,(P.start _ _ hf).2,?_⟩
    have hh := P.speed H hz (P.walk _).start_mem_support
    rw [(R.ruler _).origin,sub_zero,abs_of_nonneg ((R.ruler _).bounds _).1] at hh
    linarith [gd_tri H.connected x z (R.ruler f).left,((R.ruler f).bounds z).2,A.short _ _ hf]
  have ht := (mem_filter.mp hl).2
  have hu := no_other_remote A D U a hx ht hn
  let f := R.plan.long l
  let u := R.atlas.gate l
  have hp : u ∈ (P.walk f).support := by
    rcases A.gate_ends l with ⟨h,_⟩|⟨h,_⟩
    · unfold u
      rw [← h]
      exact (P.walk f).start_mem_support
    unfold u
    rw [← h]
    exact (P.walk f).end_mem_support
  refine ⟨u,U.gate l,(R.atlas.gate_tag _).trans ht,?_⟩
  have h₀ : |(R.ruler f).ρ x-(R.ruler f).ρ u| < 10000*R.D := lt_of_not_ge hu
  have hδ : (1:ℝ) ≤ R.Δ := by exact_mod_cast H.delta
  have hh : gd R.graph x z ≤ 2*R.radius := hd.trans (by
    rw [R.radius_eq]; nlinarith)
  have hc := H.coarse _ _ hh f (H.incidence.covers _ _ (Axes.outward ht)) (P.supported _ _ hz)
  have hj := abs_sub_le ((R.ruler f).ρ z) ((R.ruler f).ρ x) ((R.ruler f).ρ u)
  rw [abs_sub_comm _ ((R.ruler f).ρ x)] at hj
  linarith [gd_tri H.connected x z u,P.speed H hz hp]

theorem near_track (a : D.Compatible (N.table D)) (hx : (N.table D).onEdge e x) :
    ∃ z ∈ (P.walk e).support, gd R.graph x z ≤ 10011*R.D := by
  obtain ⟨f,hf,z,hz,hd⟩ := P.cover x
  by_cases h : f = e
  · subst f
    exact ⟨z,hz,hd.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))⟩
  obtain ⟨u,hu,ht,hd'⟩ := near_gate A D P U a hx hf h z hz hd
  obtain ⟨v,hv,ha,hv'⟩ := track_gate A P U (display_member D hx).1
  exact ⟨v,hv,by linarith [gd_tri H.connected x u v,P.cluster u v hu ha (ht.trans hv'.symm)]⟩

end Catalogue.Junctions
end KiwiLean.R412.Routing.Scheme

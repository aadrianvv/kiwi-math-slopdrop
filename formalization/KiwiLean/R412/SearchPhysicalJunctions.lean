import KiwiLean.R412.SearchStarPanel
import KiwiLean.R412.TrialLayout

/-! # Physical junction recognition and port flags
The chart-internal predicate is equivalent to being an actual junction of
the source-independent incidence diagram and belonging to the current tag.
Thus deduplication of shared ports is literal equality of auxiliary pegs;
a true terminal is never offered as a junction. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 1000000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Terrain.Plot
open Adaptive
variable {V E X Y C I : Type} [MetricSpace Y] {H : Diagram V E} {S : Finset E}
  {O : Host Y E} {G : SimpleGraph X} {F : Interpolation G Y} {d : ℕ} {R : ℝ}
  {T : H.Terrain S C O F d R} [Fintype E] [Fintype X] [Fintype V] (P : T.Plot I)

abbrev starRoot (c : C) := (P.ready.physical_root c).choose
abbrev chartTree (c : C) := P.ready.rooted c (P.starRoot c)
abbrev panelAt (c : C) := P.actualCatalogue.panel c

omit [Fintype E] [Fintype X] [Fintype V] in
private theorem meets_in_star {x : V} {c : C} {e : E}
    (h : H.meets e x) (t : T.sectors.tag x = c) : T.sectors.atNode c e := by
  rcases h with h|h
  · exact .inl ((congrArg _ h).trans t)
  exact .inr ((congrArg _ h).trans t)

omit [Fintype X] [Fintype V] in
theorem chart_touches (c : C) (f : P.ready.starCuts c) (x : T.sectors.Nodes c) :
    (P.chartTree c).touches f x ↔ H.meets (P.ready.plan.baseEdge c f) x.val := by
  change (((P.ready.physicalTree c).endAt f _) = x ∨
    ((P.ready.physicalTree c).endAt f _) = x) ↔ _
  cases hf : (P.ready.physicalTree c).side f (P.starRoot c) <;>
    simp [SplitTree.endAt,Grounded.physicalTree,Sectors.Roster.tree,Sectors.Roster.src,
      Sectors.Roster.dst,Subtype.ext_iff,meets,or_comm]

theorem noTip_of_internal (c : C) (x : T.sectors.Nodes c)
    (hi : (P.panelAt c).internal x) : ¬(P.chartTree c).isLeafAt x := by
  obtain ⟨f,g,fg,hf,hg⟩ := hi
  intro ht
  rcases hf with hu|hu <;> rcases hg with hv|hv
  · exact fg (ht f g false false hu hv)
  · exact fg (ht f g false true hu hv)
  · exact fg (ht f g true false hu hv)
  exact fg (ht f g true true hu hv)

theorem internal_actual (c : C) (x : T.sectors.Nodes c) :
    (P.panelAt c).internal x ↔ H.junction x.val ∧ T.sectors.tag x.val = c := by
  constructor
  · intro hi
    have hc : T.sectors.tag x.val = c := by
      by_contra hn
      exact P.noTip_of_internal c x hi (((P.ready.physicalTree c).fromRoot_tip _ _).mpr
        (P.ready.foreign_tip c x hn))
    obtain ⟨f,g,fg,hf,hg⟩ := hi
    exact ⟨⟨_,_,fun h => fg ((P.ready.roster c).one h),
      (P.chart_touches c f x).mp hf,(P.chart_touches c g x).mp hg⟩,hc⟩
  rintro ⟨⟨e,f,hef,he,hf⟩,hc⟩
  obtain ⟨a,ha⟩ := (P.ready.roster c).all e (meets_in_star he hc)
  obtain ⟨b,hb⟩ := (P.ready.roster c).all f (meets_in_star hf hc)
  exact ⟨a,b,fun h => hef (ha.symm.trans ((congrArg _ h).trans hb)),
    (P.chart_touches c a x).mpr (by rw [ha]; exact he),
    (P.chart_touches c b x).mpr (by rw [hb]; exact hf)⟩

omit [Fintype V] in
private theorem node_site {c : C} (x : T.sectors.Nodes c) (ht : T.sectors.tag x.val=c)
    (f : P.ready.starCuts c) :
    let N := P.ready.plan.baseEdge c
    let r := P.scheme.ruler (N f)
    r.sameSite (T.port x.val)
      (if (P.chartTree c).side f x = (P.ready.physicalTree c).side f (P.starRoot c)
       then r.left else r.right) := by
  intro N r
  right
  change T.tied (N f) _ _
  simp only [chartTree,(P.ready.physicalTree c).fromRoot_side_eq_reverse]
  convert T.port_tied (N f) x.val using 1
  change (if T.sectors.opposite c (N f) x.val = false then T.port (H.src (N f))
    else T.port (H.dst (N f))) = T.port (T.portEnd (N f) x.val)
  have hport : T.portEnd (N f) x.val = T.sectors.foot c (N f) x.val := by
    simp only [portEnd,ht]
    exact ite_eq_left (show T.sectors.atNode c (N f) from (P.ready.roster c).active f)
  rw [hport]
  cases q : T.sectors.opposite c (N f) x.val <;> simp [Sectors.foot,q]

def actualJunctions : P.actualCatalogue.Junctions where
  node c v := T.port (show T.sectors.Nodes c from v).val
  tag c v h := (T.peg _).trans ((P.internal_actual c v).mp h).2
  aux _ _ _ := T.auxiliary_port _
  site c v h := P.node_site v ((P.internal_actual c v).mp h).2
  clear c x h f := by
    let Q := P.chartTree c
    have hn := P.noTip_of_internal c x h
    obtain ⟨a,b,hab,_,_⟩ := h
    have hss : ¬Subsingleton (P.ready.starCuts c) := fun hs => hab (hs.elim a b)
    change (if Q.side f x then decide (Q.isLeafAt (Q.v f)) else decide (Subsingleton _)) = false
    cases t : Q.side f x
    · simp [hss]
    have hz : ¬Q.isLeafAt (Q.v f) := fun ht =>
      hn (by rw [Q.singleton_tip_side (i := true) ht t]; exact ht)
    simp [hz]

theorem onPort_actual (e : E) (x : X) :
    P.actualJunctions.onPort e x ↔ ∃ v, H.junction v ∧ H.meets e v ∧ T.port v = x := by
  constructor
  · rintro ⟨c,w,hw,hx,f,hf,he⟩
    refine ⟨w.val,((P.internal_actual c w).mp hw).1,?_,hx⟩
    rw [←he]
    exact (P.chart_touches c f w).mp hf
  rintro ⟨v,hv,he,hx⟩
  let c := T.sectors.tag v
  have hc : T.sectors.atNode c e := meets_in_star he rfl
  let w : T.sectors.Nodes c := ⟨v,e,T.sectors.mem_star.mpr hc,he⟩
  obtain ⟨f,hf⟩ := (P.ready.roster c).all e hc
  exact ⟨c,w,(P.internal_actual c w).mpr ⟨hv,rfl⟩,hx,f,
    (P.chart_touches c f w).mpr (by rw [hf]; exact he),hf⟩

def actualPorts : P.actualJunctions.Ports where
  internal e := decide (H.junction (H.dst e))
  start e := (P.onPort_actual e _).mpr ⟨_,P.ready.first e,.inl rfl,rfl⟩
  finish e h := by
    refine ⟨(P.onPort_actual e _).mpr ⟨_,of_decide_eq_true h,.inr rfl,rfl⟩,?_⟩
    intro ht
    let A := T.haloAxis e
    have he : A.left = A.right := ht
    have hh := A.origin.symm.trans ((congrArg A.t he).trans A.finish)
    exact A.long.ne hh
  only e x h := by
    obtain ⟨v,hv,he,hx⟩ := (P.onPort_actual e x).mp h
    rcases he with h|h
    · exact .inl (hx.symm.trans (congrArg T.port h.symm))
    exact .inr ⟨decide_eq_true (by rw [h]; exact hv),hx.symm.trans (congrArg T.port h.symm)⟩

#print axioms internal_actual
#print axioms onPort_actual
#print axioms actualPorts
end KiwiLean.R412.Routing.Diagram.Terrain.Plot

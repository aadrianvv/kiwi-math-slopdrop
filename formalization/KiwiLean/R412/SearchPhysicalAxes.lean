import KiwiLean.R412.SearchPhysicalJunctions
import KiwiLean.R412.SectorTests
import KiwiLean.R412.SectorPins

/-! # The orientation and stop checks of true tiles
At an actual global joint an extension may only point out of a chart on a
long tile to a different tag. This proves the asymmetric stop check: the
second assertion only needs to hold for a tile with a nonterminal far end. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 850000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Terrain.Plot
open Adaptive
variable {V E X Y C I : Type} [MetricSpace Y] {H : Diagram V E} {S : Finset E}
  {O : Host Y E} {G : SimpleGraph X} {F : Interpolation G Y} {d : ℕ} {R : ℝ}
  {T : H.Terrain S C O F d R} [Fintype E] [Fintype X] [Fintype V] (P : T.Plot I)

omit [Fintype X] [Fintype V] in
private theorem local_orientation (c : C) (l : Rays S) (hl : T.atlas.graph.src l=c)
    (f : P.ready.starCuts c) (hf : P.ready.plan.baseEdge c f = l.1.val) :
    (P.ready.physicalTree c).side f (P.starRoot c) = l.2 := by
  let Q := P.ready.physicalTree c
  have eout : P.ready.plan.baseEdge c f ∉ S := by rw [hf]; exact l.1.property
  have h := P.ready.inner_vertex c (P.ready.physical_root c).choose_spec.1 f eout
  have hh : ((P.chartTree c).u f).val = Sectors.base H l := by
    rw [h,hf,T.gate_at hl]
  calc
    _ = Q.side f ((P.chartTree c).u f) := (Q.side_endAt f _).symm
    _ = T.sectors.opposite c l.1.val (Sectors.base H l) := by
      change T.sectors.opposite c (P.ready.plan.baseEdge c f) _ = _
      rw [hf,hh]
    _ = l.2 := by
      cases hb : l.2
      · simpa only [Sectors.base,hb,Bool.false_eq_true,ite_false] using T.sectors.start (c := c) l.1.val
      simpa only [Sectors.base,hb,ite_true] using T.sectors.finish (Grounded.goes_to hl)

def actualAxes : P.actualCatalogue.Axes where
  reverse l := l.2
  flip l := rfl
  distinct := T.sectors.arcs_gap
  ends l := by
    rcases l with ⟨e,b⟩
    cases b <;> rfl
  far x l hl := by
    rcases l with ⟨e,b⟩
    cases b
    · exact T.far_right e.property hl P.ready.far
    exact T.far_left e.property hl P.ready.far
  short _ _ he := P.ready.short (P.ready.short_iff.mp he).1
  direct x e ha _ := by
    change ¬T.auxiliary x at ha
    change (T.line e).ρ (T.project e x) = (T.line e).ρ x
    rw [project,dite_eq_right ha]
  complete c x hx e he := by
    have hc := P.incident.mp he
    change T.sectors.atNode (T.tag x) e at hc
    rw [show T.tag x=c from hx] at hc
    exact (P.ready.roster c).all e hc
  orientation := P.local_orientation

private theorem left_tip {c : C} (f : P.ready.starCuts c) (h : (P.panelAt c).leftFlag f = true) :
    (P.chartTree c).isLeafAt ((P.ready.roster c).src f) := by
  let Q := P.chartTree c
  let s := (P.ready.physicalTree c).side f (P.starRoot c)
  change (if s then decide (Q.isLeafAt (Q.v f)) else decide (Subsingleton (P.ready.starCuts c))) = true at h
  cases hs : s
  · have H : Subsingleton (P.ready.starCuts c) := by simpa [hs] using h
    exact fun a b _ _ _ _ => H.elim a b
  have ht : Q.isLeafAt (Q.v f) := by simpa [hs] using h
  have he : Q.v f = (P.ready.roster c).src f := by
    change (P.ready.physicalTree c).endAt f (!s) = _
    rw [hs]; rfl
  exact he ▸ ht

private theorem right_tip {c : C} (f : P.ready.starCuts c) (h : (P.panelAt c).rightFlag f = true) :
    (P.chartTree c).isLeafAt ((P.ready.roster c).dst f) := by
  let Q := P.chartTree c
  let s := (P.ready.physicalTree c).side f (P.starRoot c)
  change (if s then decide (Subsingleton (P.ready.starCuts c)) else decide (Q.isLeafAt (Q.v f))) = true at h
  cases hs : s
  · have ht : Q.isLeafAt (Q.v f) := by simpa [hs] using h
    have he : Q.v f = (P.ready.roster c).dst f := by
      change (P.ready.physicalTree c).endAt f (!s) = _
      rw [hs]; rfl
    exact he ▸ ht
  have H : Subsingleton (P.ready.starCuts c) := by simpa [hs] using h
  exact fun a b _ _ _ _ => H.elim a b

variable [Fintype I] [Nonempty I] [DecidableEq X]

omit [DecidableEq X] in
theorem actualStops :
    Scheme.Catalogue.Junctions.Stops P.actualAxes (P.actualPorts.roads P.tracks P.tests) where
  left c f h := by
    let e := P.ready.plan.baseEdge c f
    have hn : T.sectors.tag (H.src e) ≠ c := by
      intro hx
      have hi := (P.internal_actual c ((P.ready.roster c).src f)).mpr ⟨P.ready.first e,hx⟩
      exact P.noTip_of_internal c _ hi (P.left_tip f h)
    have hc := ((P.ready.roster c).active f).resolve_left hn
    have he : e ∉ S := fun hs => hn ((T.sectors.short hs).trans hc)
    exact ⟨(⟨e,he⟩,true),hc,rfl,rfl⟩
  right c f h hI := by
    let e := P.ready.plan.baseEdge c f
    have hJ : H.junction (H.dst e) := of_decide_eq_true hI
    have hn : T.sectors.tag (H.dst e) ≠ c := by
      intro hx
      have hi := (P.internal_actual c ((P.ready.roster c).dst f)).mpr ⟨hJ,hx⟩
      exact P.noTip_of_internal c _ hi (P.right_tip f h)
    have hc := ((P.ready.roster c).active f).resolve_right hn
    have he : e ∉ S := fun hs => hn ((T.sectors.short hs).symm.trans hc)
    exact ⟨(⟨e,he⟩,false),hc,rfl,rfl⟩

#print axioms actualAxes
#print axioms actualStops
end KiwiLean.R412.Routing.Diagram.Terrain.Plot

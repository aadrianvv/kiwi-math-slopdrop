import KiwiLean.R412.SearchStarRoot
import KiwiLean.R412.Catalogue
import KiwiLean.R412.SectorIncidence

/-! # The LP catalogue exists on the actual local tile trees
No abstract catalogue is taken as input. Edges are the actual intact tiles
and outgoing long tiles, and the leaves span all cuts of the actual graph.
Extension is forbidden into any joint. Both ends are allowed on a genuine
singleton-edge chart only. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 850000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Terrain.Plot
open Adaptive
variable {V E X Y C I : Type} [MetricSpace Y] {H : Diagram V E} {S : Finset E}
  {O : Host Y E} {G : SimpleGraph X} {F : Interpolation G Y} {d : ℕ} {R : ℝ}
  {T : H.Terrain S C O F d R} [Fintype E] [Fintype X] (P : T.Plot I) (c : C)

private theorem local_gate (o : T.sectors.Nodes c) (ho : T.sectors.tag o.val=c)
    (l : Rays S) (hl : T.atlas.graph.src l = c) (e : P.ready.starCuts c)
    (he : P.ready.plan.baseEdge c e = l.1.val) (f : P.ready.starCuts c) :
    let U := P.ready.rooted c o
    let N := P.ready.plan.baseEdge c
    let m := P.scheme.ruler (N f)
    m.sameSite (T.atlas.gate l)
      (if U.side f (U.u e) = (P.ready.physicalTree c).side f o then m.left else m.right) := by
  intro U N m
  have hlong : N e ∉ S := by change P.ready.plan.baseEdge c e ∉ S; rw [he]; exact l.1.property
  have hi := P.ready.inner_vertex c ho e hlong
  let u := (U.u e).val
  have hu : T.sectors.tag u = c := by
    rw [show u = T.sectors.nearEnd c (N e) from hi]
    exact T.near_tag ((P.ready.roster c).active e)
  have gate : T.atlas.gate l = T.port u := by rw [T.gate,T.gate_at hl,← he,← hi]
  have hport : T.portEnd (N f) u = T.sectors.foot c (N f) u := by
    simp only [portEnd,hu]
    exact ite_eq_left (show T.sectors.atNode c (N f) from (P.ready.roster c).active f)
  right
  change T.tied (N f) _ _
  rw [gate]
  simp only [U,(P.ready.physicalTree c).fromRoot_side_eq_reverse]
  convert T.port_tied (N f) u using 1
  rw [hport]
  change (if T.sectors.opposite c (N f) u = false then T.port (H.src (N f))
    else T.port (H.dst (N f))) = T.port (T.sectors.foot c (N f) u)
  cases q : T.sectors.opposite c (N f) u <;> simp [Sectors.foot,q]

def actualStar (o : T.sectors.Nodes c) (ho : T.sectors.tag o.val=c) :
    P.scheme.StarShape c (T.sectors.Nodes c) (P.ready.starCuts c) where
  cut := P.ready.rooted c o
  name := ⟨P.ready.plan.baseEdge c,(P.ready.roster c).one⟩
  reverse f := (P.ready.physicalTree c).side f o
  active x hx f := by
    apply P.incident.mpr
    change T.sectors.atNode (T.tag x) _
    rw [show T.tag x=c from hx]
    exact (P.ready.roster c).active f
  exits l hl _ _ := by
    obtain ⟨e,he⟩ := (P.ready.roster c).all l.1.val (Grounded.goes_to hl)
    have hlong : P.ready.plan.baseEdge c e ∉ S := by rw [he]; exact l.1.property
    refine ⟨e,he,?_,fun _ hn => (P.ready.rooted c o).other_on_inner_side
      (P.ready.long_outer_tip c ho e hlong) hn,P.local_gate c o ho l hl e he⟩
    change 20*(d:ℝ) < (T.line (P.ready.plan.baseEdge c e)).ρ _
    exact (show 20*(d:ℝ) ≤ R by linarith [T.unit,P.ready.far]).trans_lt (T.length_long hlong)

variable [Fintype V]

/-- Every recognized physical tag gives one bona fide finite panel, including
the two-terminal exceptional convention. -/
def actualPanel (o : T.sectors.Nodes c) (ho : T.sectors.tag o.val=c)
    (hr : Subsingleton (P.ready.starCuts c) ∨ ¬(P.ready.physicalTree c).isLeafAt o) :
    P.scheme.Panel c := by
  let Q := P.ready.rooted c o
  let N := P.ready.plan.baseEdge c
  let L := {x : T.sectors.Nodes c // Q.isLeafAt x}
  let : Nonempty (P.ready.starCuts c) := P.ready.local_nonempty c
  let e₀ := Classical.arbitrary (P.ready.starCuts c)
  have hleaf : Nonempty L := by
    obtain ⟨z,_,hz⟩ := Q.tip_on_side e₀ false
    exact ⟨⟨z,hz⟩⟩
  let root : ∀ f, Q.side f o = false := (P.ready.physicalTree c).fromRoot_base o
  let back (_ : P.ready.starCuts c) := decide (Subsingleton (P.ready.starCuts c))
  let front (f : P.ready.starCuts c) := decide (Q.isLeafAt (Q.v f))
  refine {
    V := T.sectors.Nodes c
    F := P.ready.starCuts c
    K := L
    leaves := Fintype.ofFinite L
    nonempty := hleaf
    S := P.actualStar c o ho
    o := o
    leaf := ⟨Subtype.val,Subtype.val_injective⟩
    root := root
    spans := ?_
    back := back
    front := front
    pin := ?_
    form := ?_ }
  · intro f b
    obtain ⟨x,hx,ht⟩ := Q.tip_on_side f b
    exact ⟨⟨x,ht⟩,hx⟩
  · intro l _ g hg e he f
    have hne : g ≠ e := fun k => hg (k ▸ he)
    have hss : ¬Subsingleton (P.ready.starCuts c) := fun hs => hne (hs.elim _ _)
    have eq : N e=l.1.val := he
    have hl : N e ∉ S := by rw [eq]; exact l.1.property
    have ht := P.ready.long_outer_tip c ho e hl
    change (if Q.side f (Q.u e) then front f else back f) = false
    cases h : Q.side f (Q.u e)
    · simp [back,hss]
    have hn : ¬Q.isLeafAt (Q.v f) := by
      intro htip
      have ha := Q.singleton_tip_side (e := f) (i := true) htip h
      have hu : Q.isLeafAt (Q.u e) := by rw [ha]; exact htip
      exact hne (Q.only_edge_of_two_tips hu ht _)
    simp [front,hn]
  · have ho' : ∃ f, Q.u f = o := by
      obtain ⟨f,b,hf⟩ := Q.incident_at o
      cases b
      · exact ⟨f,hf⟩
      have hh := root f
      rw [←hf,Q.side_endAt] at hh
      contradiction
    by_cases hss : Subsingleton (P.ready.starCuts c)
    · right
      obtain ⟨f,hf⟩ := ho'
      have allTip (x) : Q.isLeafAt x := fun a b _ _ _ _ => hss.elim a b
      refine ⟨f,hf,fun j => hss.elim _ _,fun i => ?_,by simp [back,hss],by simp [front,allTip]⟩
      cases h : Q.side f i.val
      · exact .inl (Q.singleton_tip_side (e := f) (i := false) (allTip _) h)
      exact .inr (Q.singleton_tip_side (e := f) (i := true) (allTip _) h)
    left
    refine ⟨fun _ => by simp [back,hss],ho',fun i => ?_⟩
    have hn : ¬Q.isLeafAt o := fun h =>
      (hr.resolve_left hss) (((P.ready.physicalTree c).fromRoot_tip o o).mp h)
    obtain ⟨f,b,hf⟩ := Q.incident_at i.val
    cases b
    · have htip : Q.isLeafAt (Q.u f) := by rw [show Q.u f = i.val from hf]; exact i.property
      have h := Q.singleton_tip_side (e := f) (i := false) htip (root f)
      exact (hn (by rw [h]; exact htip)).elim
    have ht : Q.isLeafAt (Q.v f) := by rw [show Q.v f = i.val from hf]; exact i.property
    exact ⟨f,hf,by simp [front,ht]⟩

/-- The catalogue of a true physical row uses no extra hypothesis (the finite
vertex and tag enumerations are the ones exposed by the used shape). -/
def actualCatalogue : P.scheme.Catalogue where
  panel c := P.actualPanel c (P.ready.physical_root c).choose
    (P.ready.physical_root c).choose_spec.1 (P.ready.physical_root c).choose_spec.2

#print axioms actualStar
#print axioms actualPanel
#print axioms actualCatalogue
end KiwiLean.R412.Routing.Diagram.Terrain.Plot

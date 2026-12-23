import KiwiLean.R412.SectorBalance
import KiwiLean.R412.TreeLeaves

/-! # Constructing the rooted cut tree of an actual physical chart
The outward tip of an outgoing long tile is a genuine degree-one endpoint in
the local star. Distinct local edges at a foreign colour would give two links
of the reduced forest to the same neighbouring colour. The root is chosen at
an actual vertex of the owning colour. A nonsingleton chart has a nonleaf
root: it cannot extend back through the root.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
open scoped Classical
noncomputable section
namespace KiwiLean.R412.SplitTree
variable {V F : Type*} (T : SplitTree V F)

private def exchange (b a : Bool) : Bool := if b then !a else a

private theorem exchange_inj (b a d : Bool) : exchange b a = exchange b d ↔ a=d := by
  cases b <;> cases a <;> cases d <;> decide

/-- Reroot the same physical incidence tree, with the original edge names. -/
def fromRoot (o : V) : SplitTree V F where
  side f x := exchange (T.side f o) (T.side f x)
  u f := T.endAt f (T.side f o)
  v f := T.endAt f (!(T.side f o))
  cost := T.cost
  nn := T.nn
  start f := by rw [T.side_endAt]; cases T.side f o <;> decide
  finish f := by rw [T.side_endAt]; cases T.side f o <;> decide
  other e f h := congrArg (exchange _) (T.side_other_end h _ _)
  compatible e f := by
    obtain ⟨i,j,h⟩ := T.compatible e f
    exact ⟨exchange (T.side e o) i,exchange (T.side f o) j,fun x he hf =>
      h x ((exchange_inj ..).mp he) ((exchange_inj ..).mp hf)⟩
  connected Q x y hx hy := by
    obtain ⟨e,he⟩ := T.connected Q x y hx hy
    refine ⟨e,?_⟩
    cases h : T.side e o
    · exact he
    exact Ne.symm he

theorem fromRoot_base (o : V) (f : F) : (T.fromRoot o).side f o = false := by
  change exchange (T.side f o) (T.side f o) = false
  cases T.side f o <;> decide

theorem fromRoot_side_eq_reverse (o x : V) (f : F) :
    (T.fromRoot o).side f x = T.side f o ↔ T.side f x = false := by
  change exchange (T.side f o) (T.side f x) = T.side f o ↔ _
  cases T.side f o <;> cases T.side f x <;> decide

theorem fromRoot_tip (o x : V) : (T.fromRoot o).isLeafAt x ↔ T.isLeafAt x := by
  have tr (f : F) (i : Bool) : (T.fromRoot o).endAt f i =
      T.endAt f (exchange (T.side f o) i) := by
    cases h : T.side f o <;> cases i <;> simp [fromRoot,endAt,h,exchange]
  have rev (f : F) (i : Bool) : (T.fromRoot o).endAt f (exchange (T.side f o) i) =
      T.endAt f i := by
    rw [tr]
    cases T.side f o <;> cases i <;> rfl
  constructor
  · intro h f g i j hf hg
    exact h f g _ _ ((rev f i).trans hf) ((rev g j).trans hg)
  intro h f g i j hf hg
  exact h f g _ _ ((tr f i).symm.trans hf) ((tr g j).symm.trans hg)

/-- Cutting at the one incident edge isolates an actual leaf as a singleton.
This statement uses connectivity; pairwise incompatible cut bits alone do not
suffice (two coincident isolated vertices would invalidate it). -/
theorem singleton_tip_side {e : F} {i : Bool} (ht : T.isLeafAt (T.endAt e i)) {x : V}
    (hx : T.side e x = i) : x = T.endAt e i := by
  by_contra hn
  let z := T.endAt e i
  let P (u : V) := T.side e u ≠ i ∨ u = z
  have ha : P z := .inr rfl
  have hb : ¬P x := fun h => h.elim (fun h => h hx) hn
  obtain ⟨f,hf⟩ := T.connected P z x ha hb
  apply hf
  apply propext
  by_cases hfe : f=e
  · subst f
    cases i <;> simp [P,z,endAt,T.start,T.finish]
  have hfree (b : Bool) : T.endAt f b ≠ z := fun h => hfe (ht f e b i h rfl)
  have hu : T.u f ≠ z := hfree false
  have hv : T.v f ≠ z := hfree true
  simp only [P,hu,hv,or_false,T.other f e (Ne.symm hfe)]

theorem only_edge_of_two_tips {e : F} (hu : T.isLeafAt (T.u e)) (hv : T.isLeafAt (T.v e))
    (f : F) : f=e := by
  cases h : T.side e (T.u f)
  · exact hu f e false false (T.singleton_tip_side (i := false) hu h) rfl
  exact hv f e false true (T.singleton_tip_side (i := true) hv h) rfl

theorem incident_at [Nonempty F] (x : V) : ∃ f b, T.endAt f b = x := by
  let g := Classical.arbitrary F
  have hn : T.u g ≠ T.v g := fun h => Bool.false_ne_true <|
    (T.start g).symm.trans ((congrArg (T.side g) h).trans (T.finish g))
  have hy : ∃ y, y ≠ x := by
    by_cases h : T.u g=x
    · exact ⟨_,fun k => hn (h.trans k.symm)⟩
    exact ⟨_,h⟩
  obtain ⟨y,hy⟩ := hy
  obtain ⟨f,hf⟩ := T.connected (·=x) x y rfl hy
  by_cases h : T.u f=x
  · exact ⟨f,false,h⟩
  exact ⟨f,true,by
    by_contra hr
    exact hf (propext (iff_of_false h hr))⟩

theorem nonleaf_of_distinct {e g : F} (hne : e ≠ g) : ∃ x, ¬T.isLeafAt x := by
  by_contra! h
  exact hne (T.only_edge_of_two_tips (e := g) (h _) (h _) e)

theorem other_on_inner_side {e : F} (ht : T.isLeafAt (T.v e)) {f : F} (hf : f ≠ e) :
    T.inSide e false f := by
  have h (b : Bool) : T.side e (T.endAt f b) = false := by
    cases hh : T.side e (T.endAt f b)
    · rfl
    exact (hf (ht f e b true (T.singleton_tip_side (i := true) ht hh) rfl)).elim
  exact ⟨h false,h true⟩

end KiwiLean.R412.SplitTree

namespace KiwiLean.R412.Routing.Diagram.Terrain.Grounded
open Adaptive
variable {V E X Y C : Type} [MetricSpace Y] {H : Diagram V E} {S : Finset E}
  {O : Host Y E} {G : SimpleGraph X} {F : Interpolation G Y} {D R : ℝ}
  {T : H.Terrain S C O F D R} [Fintype E] (P : T.Grounded) (c : C)

abbrev starCuts := P.plan.Active c
abbrev physicalTree := (P.roster c).tree (fun _ => 1) (fun _ => zero_le_one)

theorem foreign_tip (x : T.sectors.Nodes c) (hx : T.sectors.tag x.val ≠ c) :
    (P.physicalTree c).isLeafAt x := by
  intro f g i j hf hg
  have hm (f : P.starCuts c) (i : Bool) (hf : (P.physicalTree c).endAt f i = x) :
      T.sectors.atNode (T.sectors.tag x.val) (P.plan.baseEdge c f) := by
    cases i with
    | false => exact .inl (congrArg (fun z : T.sectors.Nodes c => T.sectors.tag z.val) hf)
    | true => exact .inr (congrArg (fun z : T.sectors.Nodes c => T.sectors.tag z.val) hf)
  exact (P.roster c).one (T.sectors.far_name (Ne.symm hx)
    ((P.roster c).active f) (hm f i hf) ((P.roster c).active g) (hm g j hg))

theorem local_nonempty : Nonempty (P.starCuts c) := by
  obtain ⟨u,hu⟩ := P.colors c
  obtain ⟨e,he⟩ := P.incident u
  have h : T.sectors.atNode c e := by
    rcases he with h|h
    · exact .inl ((congrArg _ h).trans hu)
    exact .inr ((congrArg _ h).trans hu)
  obtain ⟨f,_⟩ := (P.roster c).all e h
  exact ⟨f⟩

/-- A real panel can choose an owned vertex, and it can avoid rooting at any
leaf whenever the local star has two distinct incident edges. -/
theorem physical_root :
    ∃ o : T.sectors.Nodes c, T.sectors.tag o.val = c ∧
      (Subsingleton (P.starCuts c) ∨ ¬(P.physicalTree c).isLeafAt o) := by
  by_cases hs : Subsingleton (P.starCuts c)
  · obtain ⟨u,hu⟩ := P.colors c
    obtain ⟨e,he⟩ := P.incident u
    have ha : T.sectors.atNode c e := by
      rcases he with h|h
      · exact .inl ((congrArg _ h).trans hu)
      exact .inr ((congrArg _ h).trans hu)
    exact ⟨⟨u,e,T.sectors.mem_star.mpr ha,he⟩,hu,.inl hs⟩
  have hnt : Nontrivial (P.starCuts c) := not_subsingleton_iff_nontrivial.mp hs
  obtain ⟨e,g,hg⟩ := hnt.exists_pair_ne
  obtain ⟨o,ho⟩ := (P.physicalTree c).nonleaf_of_distinct hg
  exact ⟨o,not_not.mp (fun h => ho (P.foreign_tip c o h)),.inr ho⟩

abbrev rooted (o : T.sectors.Nodes c) := (P.physicalTree c).fromRoot o

theorem inner_vertex {o : T.sectors.Nodes c} (ho : T.sectors.tag o.val = c)
    (f : P.starCuts c) (he : P.plan.baseEdge c f ∉ S) :
    ((P.rooted c o).u f).val = T.sectors.nearEnd c (P.plan.baseEdge c f) := by
  change ((P.physicalTree c).foot f o).val = _
  rw [(P.roster c).foot]
  exact T.sectors.foot_local ho ((P.roster c).active f) he

theorem long_outer_tip {o : T.sectors.Nodes c} (ho : T.sectors.tag o.val = c)
    (f : P.starCuts c) (he : P.plan.baseEdge c f ∉ S) :
    (P.rooted c o).isLeafAt ((P.rooted c o).v f) := by
  apply ((P.physicalTree c).fromRoot_tip o _).mpr
  apply P.foreign_tip
  intro hf
  have hi : T.sectors.tag ((P.rooted c o).u f).val = c := by
    rw [P.inner_vertex c ho f he]
    exact T.near_tag ((P.roster c).active f)
  apply T.sectors.outside _ he
  cases h : (P.physicalTree c).side f o with
  | false =>
    change T.sectors.tag (((P.physicalTree c).endAt f _).val) = c at hi hf
    rw [h] at hi hf
    exact hi.trans hf.symm
  | true =>
    change T.sectors.tag (((P.physicalTree c).endAt f _).val) = c at hi hf
    rw [h] at hi hf
    exact hf.trans hi.symm

#print axioms long_outer_tip
#print axioms physical_root
end KiwiLean.R412.Routing.Diagram.Terrain.Grounded

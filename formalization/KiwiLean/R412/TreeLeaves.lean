import KiwiLean.R412.TreeCuts

/-!
# R412: actual leaves span all cuts

Maximize unit-edge distance on one side of a cut, measured from the
opposite endpoint. Every incident edge at a maximizer points back to the
source; two such edges would give four crossing patterns. Thus each side
contains a genuine degree-one vertex, independently of the actual lengths.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace KiwiLean.R412.SplitTree

variable {V E : Type*} (T : SplitTree V E)

def unitTree : SplitTree V E := { T with cost := fun _ => 1, nn := fun _ => zero_le_one }

/-- A terminal vertex, distinct from the numerical end-coordinate `SplitTree.tip`. -/
def isLeafAt (x : V) : Prop :=
  ∀ (f g : E) (i j : Bool), T.endAt f i = x → T.endAt g j = x → f = g

private theorem flip_side {f : E} {i : Bool} {x y : V} (hx : T.endAt f i = x)
    (hy : T.side f x ≠ T.side f y) :
    T.side f y = T.side f (T.endAt f (!i)) := by
  rw [← hx,T.side_endAt] at hy
  rw [T.side_endAt]
  revert hy
  cases i <;> cases T.side f y <;> simp

theorem tip_of_one_direction {x y : V}
    (h : ∀ f i, T.endAt f i = x → T.side f x ≠ T.side f y) : T.isLeafAt x := by
  intro f g i j hf hg
  by_contra hne
  apply T.no_crossing (e := f) (f := g) (x := x) (y := y)
    (a := T.endAt g (!j)) (b := T.endAt f (!i))
  · exact ⟨by rw [← hg,T.side_other_end hne j (!j)],T.flip_side hf (h f i hf),h f i hf⟩
  · exact ⟨by rw [← hf,T.side_other_end (Ne.symm hne) i (!i)],T.flip_side hg (h g j hg),h g j hg⟩

variable [Fintype E]

theorem extends_unit {f : E} {i : Bool} {y : V} (hy : T.side f y = i) :
    pdist T.unitTree.metric (T.endAt f i) y <
      pdist T.unitTree.metric (T.endAt f (!i)) y := by
  have hh := T.unitTree.across f y
  change pdist T.unitTree.metric (T.v f) y = pdist T.unitTree.metric (T.u f) y +
    (if T.side f y then -(1:ℝ) else 1) at hh
  cases i <;> simp [hy,endAt] at hh ⊢ <;> linarith

variable [Fintype V]

theorem tip_on_side (e : E) (b : Bool) : ∃ x, T.side e x = b ∧ T.isLeafAt x := by
  let S := univ.filter fun x => T.side e x = b
  let y := T.endAt e (!b)
  have he : T.endAt e b ∈ S := mem_filter.mpr ⟨mem_univ _,T.side_endAt _ _⟩
  obtain ⟨x,hx,hm⟩ := exists_max_image S (fun z => pdist T.unitTree.metric z y) ⟨_,he⟩
  have hxb := (mem_filter.mp hx).2
  refine ⟨x,hxb,T.tip_of_one_direction (y := y) ?_⟩
  intro f i hi hh
  have hne : e ≠ f := by
    rintro rfl
    unfold y at hh
    rw [hxb,T.side_endAt] at hh
    cases b <;> contradiction
  have ht : T.endAt f (!i) ∈ S := mem_filter.mpr
    ⟨mem_univ _,by rw [T.side_other_end hne (!i) i,hi,hxb]⟩
  have hy : T.side f y = i := by rw [← hh,← hi,T.side_endAt]
  exact (T.extends_unit hy).not_ge (by simpa only [hi] using hm _ ht)

end KiwiLean.R412.SplitTree

namespace KiwiLean.R412.TreeCuts

variable {V : Type*} {G : SimpleGraph V} (T : SplitTree V G.edgeSet)
  (hid : ∀ e, s(T.u e,T.v e) = e.val)

include hid in
theorem incident {x y : V} (h : G.Adj x y) :
    ∃ (e : G.edgeSet) (b : Bool), T.endAt e b = x ∧ T.endAt e (!b) = y := by
  let e : G.edgeSet := ⟨s(x,y),(G.mem_edgeSet).mpr h⟩
  rcases Sym2.eq_iff.mp (hid e : s(T.u e,T.v e) = s(x,y)) with he|he
  · exact ⟨e,false,he.1,he.2⟩
  · exact ⟨e,true,he.2,he.1⟩

variable [Fintype V] [Fintype G.edgeSet] [G.LocallyFinite]

include hid in
theorem degree_one_spans : T.spans (fun x : {x : V // G.degree x = 1} => x.val) := by
  intro e b
  obtain ⟨x,hx,ht⟩ := T.tip_on_side e b
  suffices G.degree x = 1 from ⟨⟨x,this⟩,hx⟩
  have hy : T.side e (T.endAt e (!b)) ≠ T.side e x := by
    rw [T.side_endAt,hx]
    cases b <;> decide
  obtain ⟨f,hf⟩ := T.connected (fun z => z = x) x (T.endAt e (!b)) rfl
    (fun h => hy (congrArg _ h))
  have ha : G.Adj (T.u f) (T.v f) := (G.mem_edgeSet).mp ((hid f).symm ▸ f.property)
  have hex : ∃ y, G.Adj x y := by
    by_cases h : T.u f = x
    · exact ⟨_,h ▸ ha⟩
    have h' : T.v f = x := by
      by_contra hh
      exact hf (propext (iff_of_false h hh))
    exact ⟨_,h' ▸ ha.symm⟩
  obtain ⟨y,hy⟩ := hex
  refine degree_eq_one_iff_existsUnique_adj.mpr ⟨y,hy,?_⟩
  intro z hz
  obtain ⟨g,i,hi,hi'⟩ := incident T hid hy
  obtain ⟨g',j,hj,hj'⟩ := incident T hid hz
  have he := ht g g' i j hi hj
  subst g'
  have hij := congrArg (T.side g) (hi.trans hj.symm)
  rw [T.side_endAt,T.side_endAt] at hij
  rw [← hj',← hi',hij]

end KiwiLean.R412.TreeCuts

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-! An arbitrary (not necessarily continuous or measurable) choice at each radius
allows extraction of a uniform bound, including when each fibre is infinite,
noncompact or has no maximizer. The truncation eliminates any boundedness
assumption on the observations at a fixed radius. -/
namespace KiwiLean.R404
open Set Filter

theorem uniform_bound_of_all_frozen_choices {X:Type*} (d:X) (S:ℝ→Set X)
    (score:ℝ→X→ℝ) (hne:∀ᶠ t:ℝ in atTop,(S t).Nonempty)
    (law:∀f:ℝ→X,(∀ᶠ t in atTop,f t∈S t) →
      ∃B:ℝ,0≤B ∧ ∀ᶠ t in atTop,score t (f t)≤B) :
    ∃ B:ℝ,0≤B ∧ ∀ᶠ t in atTop,∀x∈S t, score t x≤B := by
  classical
  let V (t:ℝ):Set ℝ:=(fun x=>min (score t x) t) '' S t
  have cap (t:ℝ) (ht:(S t).Nonempty):∃x∈S t,sSup (V t)-1<min (score t x) t:=by
    obtain ⟨y,⟨x,hx,rfl⟩,h⟩:=exists_lt_of_lt_csSup (ht.image (fun x=>min (score t x) t))
      (show sSup (V t)-1<sSup (V t) from sub_lt_self _ zero_lt_one)
    exact ⟨x,hx,h⟩
  let f (t:ℝ):X:=if h:(S t).Nonempty then (cap t h).choose else d
  have eq (t:ℝ) (ht:(S t).Nonempty):f t=(cap t ht).choose:=dite_eq_left ht
  have ok:∀ᶠ t in atTop,f t∈S t:=by
    filter_upwards [hne] with t ht
    rw [eq t ht]
    exact (cap t ht).choose_spec.1
  obtain ⟨B,B0,H⟩:=law f ok
  refine ⟨B+1,by linarith only [B0],?_⟩
  filter_upwards [hne,H,eventually_gt_atTop (B+1)] with t ht hB big x hx
  have upper: BddAbove (V t):=by
    refine ⟨t,?_⟩
    rintro y ⟨z,_,rfl⟩
    exact min_le_right _ _
  have bound:=le_csSup upper (Set.mem_image_of_mem (fun z=>min (score t z) t) hx)
  have pick: sSup (V t)-1<min (score t (f t)) t:=by rw [eq t ht];exact (cap t ht).choose_spec.2
  have capB: min (score t (f t)) t≤B:=(min_le_left _ _).trans hB
  by_contra! fail
  have too:B+1<min (score t x) t:=lt_min fail big
  change min (score t x) t≤sSup (V t) at bound
  linarith only [bound,pick,capB,too]

#print axioms uniform_bound_of_all_frozen_choices
end KiwiLean.R404

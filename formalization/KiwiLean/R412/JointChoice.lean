import KiwiLean.R412.StarRecords

/-!
# R412: the coherent final pseudometric on actual projected words

One single reduced route minimizes the largest of the directional
sums, with the radial array included as one of them. Only after
this joint minimization is the maximum with the old clock taken.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.StarPlan

variable {X B L E J : Type*} [Fintype L] [DecidableEq L] {A : Atlas X B L}

@[instance_reducible] def enlarge (P Q : PseudoMetricSpace X) : PseudoMetricSpace X where
  dist x y := max (pdist P x y) (pdist Q x y)
  dist_self _ := by rw [pdist_zero,pdist_zero,max_self]
  dist_comm _ _ := by rw [pdist_sym P,pdist_sym Q]
  dist_triangle x y z := max_le
    ((pdist_tri P x y z).trans (add_le_add (le_max_left ..) (le_max_left ..)))
    ((pdist_tri Q x y z).trans (add_le_add (le_max_right ..) (le_max_right ..)))

variable (V : StarPlan A E) (g : J → E → PseudoMetricSpace X) (b : ℝ)
  (P D : PseudoMetricSpace X)

structure Joint : Prop where
  dominates : ∀ x y, pdist P x y ≤ pdist D x y
  best : ∀ x y, ∃ p ∈ A.choices x y,
    (∀ i, (V.parts x y p).cost (g i)/b ≤ pdist D x y) ∧
    ∀ q, A.path x y q → ∀ t, (∀ i, (V.parts x y q).cost (g i)/b ≤ t) →
      ∀ i, (V.parts x y p).cost (g i)/b ≤ t
  upper : ∀ x y p, A.path x y p → ∀ t, pdist P x y ≤ t →
    (∀ i, (V.parts x y p).cost (g i)/b ≤ t) → pdist D x y ≤ t

variable {b}

theorem joint [Fintype J] [Nonempty J] (hb : 0 < b) (hc : ∀ x y, ∃ p, A.path x y p) :
    ∃ D, V.Joint g b P D := by
  let S := fun i => V.array (g i) hb
  obtain ⟨Q,best,h,hm⟩ := star_quotient S hc
  have he (x y p) (hp : A.path x y p) (t : ℝ)
      (ht : ∀ i, (V.parts x y p).cost (g i)/b ≤ t) : pdist Q x y ≤ t :=
    (hm x y p hp).trans (commonMax_le fun i => (V.records _ _ _ _ _ hp).trans_le (ht i))
  refine ⟨enlarge P Q,fun _ _ => le_max_left ..,fun x y => ?_,fun x y p hp t hd ht =>
    max_le hd (he x y p hp t ht)⟩
  obtain ⟨hp,hq,_,hcost⟩ := h x y
  have hu (i : J) : (V.parts x y (best x y)).cost (g i)/b ≤ pdist Q x y :=
    (V.records _ _ _ _ _ hq).symm.trans_le (hcost i)
  exact ⟨best x y,mem_filter.mpr ⟨hp,hq⟩,fun i => (hu i).trans (le_max_right ..),
    fun q hv t ht i => (hu i).trans (he x y q hv t ht)⟩

end KiwiLean.R412.StarPlan

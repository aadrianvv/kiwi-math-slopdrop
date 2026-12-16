import KiwiLean.R398.PeelCutSpeed

/-!
# An entire crosscut, not just its individual visits

Choose the first exit of a continuous arc from a ball about its
starting value. If every subarc inside the physical cap has small
length, the exit is impossible. This prevents a hidden union over
many disjoint fragments of a single crosscut.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Crosscut
open MeasureTheory

theorem abs_between {a b c : ℝ} (hc : c ∈ uIcc a b) : |c-a| ≤ |b-a| := by
  rcases mem_uIcc.mp hc with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h.1),abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
    exact sub_le_sub_right h.2 _
  · rw [abs_of_nonpos (sub_nonpos.mpr h.2),abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
    exact neg_le_neg (sub_le_sub_right h.1 _)

theorem first_level {f : ℝ → ℝ} {a b r : ℝ} (c : ContinuousOn f (uIcc a b))
    (start : f a ≤ r) (reach : r ≤ f b) :
    ∃ t ∈ uIcc a b, f t = r ∧ ∀ u ∈ uIcc a t, f u ≤ r := by
  let S := uIcc a b ∩ f ⁻¹' {r}
  have sub : closure S ⊆ uIcc a b := closure_minimal inter_subset_left isCompact_uIcc.isClosed
  have closed : IsClosed S := by
    apply isClosed_of_closure_subset
    have map : MapsTo f S {r} := fun _ h => h.2
    have lift := map.closure_of_continuousOn (c.mono sub)
    rw [isClosed_singleton.closure_eq] at lift
    exact fun _ h => ⟨sub h,lift h⟩
  have cmp : IsCompact S := isCompact_uIcc.of_isClosed_subset closed inter_subset_left
  obtain ⟨s,hs,eq⟩ := isPreconnected_uIcc.intermediate_value left_mem_uIcc right_mem_uIcc
    c (show r ∈ Icc _ _ from ⟨start,reach⟩)
  obtain ⟨t,⟨ht,level⟩,best⟩ := cmp.exists_isMinOn ⟨s,hs,eq⟩
    (show ContinuousOn (fun x => |x-a|) S by fun_prop)
  change f t = r at level
  refine ⟨t,ht,level,?_⟩
  intro u hu
  by_contra! above
  have incl := (uIcc_subset_uIcc_left hu).trans (uIcc_subset_uIcc_left ht)
  obtain ⟨w,hw,eqw⟩ := isPreconnected_uIcc.intermediate_value left_mem_uIcc right_mem_uIcc
    (c.mono incl) (show r ∈ Icc _ _ from ⟨start,above.le⟩)
  have le : |t-a| ≤ |w-a| := best ⟨incl hw,eqw⟩
  have lt : u ≠ t := fun e => above.ne (e ▸ level.symm)
  rcases mem_uIcc.mp hu with h|h
  · have less : |u-a| < |t-a| := by
      rw [abs_of_nonneg (sub_nonneg.mpr h.1),
        abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
      exact sub_lt_sub_right (h.2.lt_of_ne lt) _
    exact less.not_ge (le.trans (abs_between hw))
  · have less : |u-a| < |t-a| := by
      rw [abs_of_nonpos (sub_nonpos.mpr h.2),
        abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
      exact neg_lt_neg (sub_lt_sub_right (h.1.lt_of_ne lt.symm) _)
    exact less.not_ge (le.trans (abs_between hw))

theorem stop_arc {f : ℝ → ℂ} {a b r R : ℝ} {z : ℂ} (c : ContinuousOn f (uIcc a b))
    (rp : 0 < r) (start : r + dist (f a) z < R)
    (bound : ∀ t ∈ uIcc a b, MapsTo f (uIcc a t) (ball z R) → dist (f t) (f a) < r) :
    dist (f b) (f a) < r := by
  by_contra! above
  have cc : ContinuousOn (fun t => dist (f t) (f a)) (uIcc a b) := by
    simp_rw [dist_eq_norm]
    exact (c.sub continuousOn_const).norm
  obtain ⟨t,ht,eq,below⟩ := first_level cc
    (by simpa only [dist_self] using rp.le) above
  refine eq.not_lt (bound t ht ?_)
  intro u hu
  exact mem_ball.mpr ((dist_triangle _ (f a) _).trans_lt
    ((add_le_add_left (below u hu) _).trans_lt start))

theorem narrow {F : ℂ → ℂ} {U : Set ℂ} (op : IsOpen U) (diff : DifferentiableOn ℂ F U)
    (inj : InjOn F U) (z : ℂ) {A B R r : ℝ} (lt : A < B) (rp : 0 < r) (cap : 0 < R)
    (wide : 4*R^2 < (B-A)*(r/8)^2) :
    ∃ x ∈ Ioo A B, ∀ a b : ℝ, |b-a| ≤ 2*π → MapsTo (point x) (uIcc a b) U →
      r + dist (F (point x a)) z < R → dist (F (point x b)) (F (point x a)) < r := by
  let S := U ∩ F ⁻¹' ball z R
  have os : IsOpen S := diff.continuousOn.isOpen_inter_preimage op isOpen_ball
  have ds := diff.mono (show S ⊆ U from inter_subset_left)
  have injS := inj.mono (show S ⊆ U from inter_subset_left)
  obtain ⟨int,le⟩ := area os ds injS cap (show MapsTo F S (ball z R) from fun _ h => h.2)
  obtain ⟨x,hx,i,small⟩ := slice int (energy_nonneg _ _) lt (le.trans_lt wide)
  refine ⟨x,hx,?_⟩
  intro a b short arc start
  have cont : ContinuousOn (F ∘ point x) (uIcc a b) :=
    diff.continuousOn.comp (fun t _ => (point_deriv x t).continuousAt.continuousWithinAt) arc
  apply stop_arc cont rp start
  intro t ht inside
  have sub : MapsTo (point x) (uIcc a t) S :=
    fun u hu => ⟨arc (uIcc_subset_uIcc_left ht hu),inside hu⟩
  exact (short_arc os ds (by positivity : 0 < r/8) i small
    ((abs_between ht).trans short) sub).trans_lt (by linarith only [rp])


end Crosscut
end
end KiwiLean.R398.Arm.Transform.Stop.Peel

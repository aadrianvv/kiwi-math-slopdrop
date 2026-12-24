import KiwiLean.S0005.ModeBounds

/-! S0005. The Laplacian grows quadratically with frequency. The
first-order terms grow only linearly, so the off-diagonal second
moments and hence the crossed fourth moments tend to zero. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Mode Filter Topology
set_option autoImplicit false

theorem Mode.large_lap (a : Mode) (large : 2*(2*a.p+2:ℝ) ≤ a.scale) :
    a.scale^2 / 4 ≤ |a.lap| := by
  refine le_trans ?_ (neg_le_abs _)
  rw [lap]
  have lt : 1 < a.scale := by linarith
  rw [scale,max_eq_right (by exact le_of_not_ge (fun e => lt.not_ge (max_le le_rfl e)))] at large ⊢
  have t := pow_le_pow_left₀ (by positivity) large 2
  rw [sq_abs] at t ⊢
  nlinarith

theorem Mode.join_grows (a : Mode) {k : ℕ → Mode}
    (hk : Tendsto (fun n => (k n).scale) atTop atTop) :
    Tendsto (fun n => (a.join (k n)).scale) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hk.eventually (eventually_ge_atTop (b + |(a.k:ℝ)|))] with n le
  apply le_of_add_le_add_right (le.trans _)
  refine max_le ((a.join (k n)).one_le_scale.trans ?_) ?_
  · exact le_add_of_nonneg_right (abs_nonneg _)
  apply le_trans _ (add_le_add (a.join (k n)).abs_le_scale le_rfl)
  simpa only [Mode.join,Int.cast_add,add_sub_cancel_left] using
    abs_sub ((a.k:ℝ) + (k n).k) (a.k:ℝ)

namespace DynkinMoments
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {o : Observations Ω} (h : DynkinMoments μ o)
include h

theorem second_decay {a i j : ℕ → Mode} {m p q : ℕ}
    (ha : ∀ n, (a n).p = m) (hi : ∀ n, (i n).p = p) (hj : ∀ n, (j n).p = q)
    (grow : Tendsto (fun n => (a n).scale) atTop atTop) :
    Tendsto (fun n => ‖o.second μ (a n) (i n) (j n)‖) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := 4 * o.wideCost μ m p q)).div_atTop grow)
  filter_upwards [grow.eventually (eventually_ge_atTop (2*(2*m+2:ℝ)))] with n large
  rw [←ha n,←hi n,←hj n]
  rw [←ha n] at large
  have b := (mul_le_mul_of_nonneg_right ((a n).large_lap large) (norm_nonneg _)).trans
    (h.wide_bound (a n) (i n) (j n))
  rw [le_div_iff₀ (a n).scale_pos]
  apply le_of_mul_le_mul_right _ (a n).scale_pos
  linarith

theorem term_decay (i j : Mode) {k l : ℕ → Mode} {r s : ℕ}
    (hk : ∀ n, (k n).p = r) (hl : ∀ n, (l n).p = s)
    (grow : Tendsto (fun n => (k n).scale) atTop atTop) :
    Tendsto (fun n => o.linkTerm μ i j (k n) (l n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have d := h.second_decay (a := fun n => i.join (k n)) (i := fun _ => j)
    (m := i.p+r+1) (p := j.p) (by intro n; simp [Mode.join,hk]) (fun _ => rfl) hl (i.join_grows grow)
  have f := (tendsto_const_nhds (x := cap i.p r)).mul d
  rw [mul_zero] at f
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ f
  intro n
  rw [Observations.linkTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs,←hk n]
  exact mul_le_mul_of_nonneg_right (i.link_le _) (norm_nonneg _)

theorem pair_decay (i j : Mode) {k l : ℕ → Mode} {r s : ℕ}
    (hk : ∀ n, (k n).p = r) (hl : ∀ n, (l n).p = s)
    (gk : Tendsto (fun n => (k n).scale) atTop atTop)
    (gl : Tendsto (fun n => (l n).scale) atTop atTop) :
    Tendsto (fun n => ‖o.pair μ i j (k n) (l n)‖) atTop (𝓝 0) := by
  have f := (((h.term_decay i j hk hl gk).add (h.term_decay i j hl hk gl)).add
    (h.term_decay j i hk hl gk)).add (h.term_decay j i hl hk gl)
  simp only [add_zero] at f
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (tendsto_zero_iff_norm_tendsto_zero.mp f)
  intro n
  rw [←h.four,norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (le_trans (by simp; linarith)
    (Complex.re_le_norm _))

end DynkinMoments
#print axioms DynkinMoments.pair_decay
end KiwiLean.S0005

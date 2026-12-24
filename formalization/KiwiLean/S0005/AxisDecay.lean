import KiwiLean.S0005.AxisBounds

/-! S0005. The leading term of the scalar angular Laplacian is
−k²(1−x²). This is precisely the weighted term needed for decay
of the cross brackets. -/
noncomputable section
namespace KiwiLean.S0005.Axis
open MeasureTheory Mode Filter Topology
set_option autoImplicit false

theorem weighted_bound (d : ℕ) (a : Mode) {u v w : ℂ} {c : ℝ} (hu : ‖u‖ ≤ c) (hv : ‖v‖ ≤ c) :
    (a.k:ℝ)^2 * ‖w‖ ≤
      ((order a * (2*a.p+d:ℝ) + |(d:ℝ)-1|) * c) * a.scale + 2 * ‖lap d a u v w‖ := by
  let r : ℝ := order a * (2*a.p+d:ℝ)
  let s : ℝ := ((d:ℝ)-1) * a.k
  have p : 0 ≤ r := mul_nonneg (order_pos _).le (by positivity)
  have e : (((a.k:ℝ)^2:ℝ):ℂ)*w =
      ((r:ℂ)*u - (s:ℂ)*Complex.I*v) - 2*lap d a u v w := by
    unfold r s lap
    ring
  have z := norm_sub_le ((r:ℂ)*u - (s:ℂ)*Complex.I*v) (2*lap d a u v w)
  rw [←e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    norm_mul (2:ℂ)] at z
  norm_num only [Complex.norm_ofNat] at z
  refine z.trans (add_le_add ((norm_sub_le ..).trans ?_) le_rfl)
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,show |s| = |(d:ℝ)-1| * |(a.k:ℝ)|
    from abs_mul ..]
  have x := (mul_le_mul_of_nonneg_left hu p).trans
    (le_mul_of_one_le_right (mul_nonneg p ((norm_nonneg _).trans hu)) a.one_le_scale)
  have y := mul_le_mul (mul_le_mul_of_nonneg_left a.abs_le_scale (abs_nonneg ((d:ℝ)-1)))
    hv (norm_nonneg _) (mul_nonneg (abs_nonneg _) a.scale_pos.le)
  refine (add_le_add x y).trans_eq ?_
  unfold r
  ring

theorem link_sharp (i j : Mode) {u w : ℂ} {c : ℝ} (hu : ‖u‖ ≤ c) :
    ‖link i j u w‖ ≤ (order i * order j * c) / j.scale + ‖w‖ := by
  rw [link,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos i.scale_pos,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos j.scale_pos,
    div_le_iff₀ (mul_pos i.scale_pos j.scale_pos)]
  have p := mul_pos (order_pos i) (order_pos j)
  have a := (mul_le_mul_of_nonneg_left hu p.le).trans (le_mul_of_one_le_right
    (mul_nonneg p.le ((norm_nonneg _).trans hu)) i.one_le_scale)
  have b := mul_le_mul_of_nonneg_right
    (mul_le_mul i.abs_le_scale j.abs_le_scale (abs_nonneg _) i.scale_pos.le) (norm_nonneg w)
  refine (grad_le ..).trans ((add_le_add a b).trans_eq ?_)
  have nj := j.scale_pos.ne'
  field_simp

namespace Moments
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {o : Data Ω} {d : ℕ} (h : Moments μ o d)
include h

theorem second_decay {a i j : ℕ → Mode} {m p q : ℕ}
    (ha : ∀ n, (a n).p = m) (hi : ∀ n, (i n).p = p) (hj : ∀ n, (j n).p = q)
    (grow : Tendsto (fun n => (a n).scale) atTop atTop) :
    Tendsto (fun n => ‖o.second μ d .belt (a n) (i n) (j n)‖) atTop (𝓝 0) := by
  let c := (((2*m+2:ℝ) * (2*m+d:ℝ) + |(d:ℝ)-1|) * o.secondCost μ d m p q)
    + 2 * o.wideCost μ d m p q
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := c)).div_atTop grow)
  filter_upwards [grow.eventually (eventually_gt_atTop 1)] with n large
  have e : (a n).scale^2 = ((a n).k:ℝ)^2 := by
    rw [scale,max_eq_right (by exact le_of_not_ge (fun z => large.not_ge (max_le le_rfl z))),sq_abs]
  have t := (weighted_bound d (a n) (h.second_bound .one _ (i n) (j n))
    (h.second_bound .axis _ _ _)).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (h.wide_bound (a n) (i n) (j n)) (by norm_num)))
  rw [←e] at t
  rw [le_div_iff₀ (a n).scale_pos]
  apply le_of_mul_le_mul_right _ (a n).scale_pos
  unfold c
  rw [←ha n,←hi n,←hj n]
  unfold order at t
  linarith

theorem term_decay (i j : Mode) {k l : ℕ → Mode} {r s : ℕ}
    (hk : ∀ n, (k n).p = r) (hl : ∀ n, (l n).p = s)
    (grow : Tendsto (fun n => (k n).scale) atTop atTop) :
    Tendsto (fun n => o.linkTerm μ d i j (k n) (l n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have b := h.second_decay (a := fun n => i.join (k n)) (i := fun _ => j)
    (m := i.p+r+1) (p := j.p) (by intro n; simp [Mode.join,hk]) (fun _ => rfl) hl (i.join_grows grow)
  have f := ((tendsto_const_nhds (x := order i * (2*r+2:ℝ) *
    o.secondCost μ d (i.p+r+1) j.p s)).div_atTop grow).add b
  rw [zero_add] at f
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ f
  intro n
  rw [Data.linkTerm,←hk n,←hl n]
  exact link_sharp _ _ (h.second_bound ..)

theorem pair_decay (i j : Mode) {k l : ℕ → Mode} {r s : ℕ}
    (hk : ∀ n, (k n).p = r) (hl : ∀ n, (l n).p = s)
    (gk : Tendsto (fun n => (k n).scale) atTop atTop)
    (gl : Tendsto (fun n => (l n).scale) atTop atTop) :
    Tendsto (fun n => ‖o.pair μ d i j (k n) (l n)‖) atTop (𝓝 0) := by
  have f := (((h.term_decay i j hk hl gk).add (h.term_decay i j hl hk gl)).add
    (h.term_decay j i hk hl gk)).add (h.term_decay j i hl hk gl)
  simp only [add_zero] at f
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (tendsto_zero_iff_norm_tendsto_zero.mp f)
  intro n
  rw [←h.four,norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (le_trans (by simp; linarith)
    (Complex.re_le_norm _))

end Moments
#print axioms Moments.pair_decay
end KiwiLean.S0005.Axis

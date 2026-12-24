import KiwiLean.R404.TriangularClockFaces

/-!
# From a disk limit and fixed-scale face comparisons to the GPS clock

The fixed-scale ratio limits need neither a known formula nor a
uniform modulus. At each tolerance freeze one inner square, take
the spacing to zero, then use the comparison to show the normalized
single-site square weights form a Cauchy filter.
-/

namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm MeasureTheory Set Real Filter
open scoped Topology
noncomputable section

private theorem fixed_approximation {f : ℝ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ z : ℝ, ∀ᶠ R in atTop, |f R-z| < ε) :
    ∃ c : ℝ, Tendsto f atTop (𝓝 c) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε hp
  obtain ⟨z,hz⟩ := h (ε/2) (half_pos hp)
  refine ⟨{x : ℝ | |x-z| < ε/2},hz,?_⟩
  intro x hx y hy
  rw [Real.dist_eq]
  have xx := abs_lt.mp (show |x-z| < ε/2 from hx)
  have yy := abs_lt.mp (show |y-z| < ε/2 from hy)
  exact abs_lt.mpr ⟨by linarith only [xx.1,yy.2],by linarith only [xx.2,yy.1]⟩

private theorem choose_cutoff (L : ℝ) {κ ε : ℝ} (hk : 0 < κ) (hp : 0 < ε) :
    ∃ b ∈ Ioo (0:ℝ) (1/4), L*b^κ < ε := by
  have inv : Tendsto (fun n : ℝ => n⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have small : Tendsto (fun n : ℝ => L*(n⁻¹)^κ) atTop (𝓝 0) := by
    simpa only [mul_zero] using (inv.rpow_const_nhds_zero hk).const_mul L
  obtain ⟨n,⟨good,lt⟩,pos⟩ :=
    ((small.eventually (eventually_lt_nhds hp)).and
      (inv.eventually (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num))) |>.and
        (eventually_gt_atTop (0:ℝ))).exists
  exact ⟨n⁻¹,⟨inv_pos.mpr pos,lt⟩,good⟩

variable {Q D : OuterTest} {A K κ C d : ℝ} {T : ℝ → Set Site}

theorem scale_limit (disk : DiskInput T C d) (faces : ShapeInput Q D A K κ) :
    ∃ c ∈ Icc (d/(2:ℝ)^(5/4:ℝ)) d, Sharp fourArm c := by
  let f : ℝ → ℝ := fun R => weight (exterior R)*R^(5/4:ℝ)
  have center := disk.center
  have h : ∀ ε : ℝ, 0 < ε → ∃ z : ℝ, ∀ᶠ R in atTop, |f R-z| < ε := by
    intro ε hp
    obtain ⟨b,hb,small⟩ := choose_cutoff (A*K*(d+1)) faces.power (half_pos hp)
    obtain ⟨L,hL⟩ := faces.fixed b hb
    let approx : ℝ → ℝ := fun R =>
      chance (Q b R)/chance (D b R)*(weight (diskExit R)*R^(5/4:ℝ))
    have conv : Tendsto approx atTop (𝓝 (L*d)) := hL.mul center
    refine ⟨L*d,?_⟩
    filter_upwards [faces.compare disk hb,Metric.tendsto_nhds.mp conv (ε/2) (half_pos hp)]
      with R cmp near
    rw [Real.dist_eq] at near
    have le : |f R-approx R| < ε/2 := cmp.trans_lt small
    exact (abs_sub_le (f R) (approx R) (L*d)).trans_lt
      ((add_lt_add le near).trans_eq (add_halves ε))
  obtain ⟨c,lim⟩ := fixed_approximation h
  have lo := center.dilate (b := 2) (by norm_num)
  have hi := center.shift (-1)
  have lower : d/(2:ℝ)^(5/4:ℝ) ≤ c := by
    apply le_of_tendsto_of_tendsto lo lim
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
    exact mul_le_mul_of_nonneg_right (weight_mono (exterior_sandwich R).1)
      (Real.rpow_nonneg rp.le _)
  have upper : c ≤ d := by
    apply le_of_tendsto_of_tendsto lim hi
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
    have sub := (exterior_sandwich R).2
    rw [sub_eq_add_neg] at sub
    exact mul_le_mul_of_nonneg_right (weight_mono sub) (Real.rpow_nonneg rp.le _)
  refine ⟨c,⟨lower,upper⟩,lim.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hr
  rw [fourArm_eq hr]

theorem normalized_clock (disk : DiskInput T C d) (faces : ShapeInput Q D A K κ) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun R : ℝ => fourArm R*R^(5/4:ℝ)) atTop (𝓝 c) := by
  obtain ⟨c,hc,lim⟩ := scale_limit disk faces
  have pos := disk.positive
  exact ⟨c,(show 0 < d/(2:ℝ)^(5/4:ℝ) by positivity).trans_le hc.1,lim⟩

end
end KiwiLean.R404.Triangular.Clock

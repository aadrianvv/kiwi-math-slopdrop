import KiwiLean.R404.TriangularClockSquare

/-!
# Removing a bounded discretization error in the four-arm disk law

An external disk theorem can be stated for any family of outside
masks whose rims stay within a fixed number of lattice spacings
of the target circle. A sandwich gives the same constant for
center cutoff. The square then has positive, bounded normalized
mass, without inferring the existence of its limit from this alone.
-/

namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm MeasureTheory Set Real Filter
open scoped Topology
noncomputable section

def Sharp (f : ℝ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun R : ℝ => f R * R^(5/4:ℝ)) atTop (𝓝 c)

theorem Sharp.shift {f : ℝ → ℝ} {c : ℝ} (H : Sharp f c) (a : ℝ) :
    Sharp (fun R => f (R+a)) c := by
  have shift : Tendsto (fun R : ℝ => R+a) atTop atTop :=
    tendsto_atTop_add_const_right atTop a tendsto_id
  have err : Tendsto (fun R : ℝ => a*(R+a)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using (tendsto_inv_atTop_zero.comp shift).const_mul a
  have ratio : Tendsto (fun R : ℝ => R/(R+a)) atTop (𝓝 1) := by
    have d : Tendsto (fun R : ℝ => 1-a*(R+a)⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub err
    refine d.congr' ?_
    filter_upwards [shift.eventually (eventually_gt_atTop (0:ℝ))] with R pos
    change 0 < R+a at pos
    field_simp
    ring
  have ratio' : Tendsto (fun R : ℝ => (R/(R+a))^(5/4:ℝ)) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using ratio.rpow_const (p := (5/4:ℝ)) (Or.inl one_ne_zero)
  unfold Sharp at H ⊢
  have p := (H.comp shift).mul ratio'
  rw [mul_one] at p
  refine p.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),shift.eventually (eventually_gt_atTop (0:ℝ))]
    with R rp pos
  change 0 < R+a at pos
  change f (R+a)*(R+a)^(5/4:ℝ)*(R/(R+a))^(5/4:ℝ) = _
  rw [Real.div_rpow rp.le pos.le]
  have h := Real.rpow_pos_of_pos pos (5/4:ℝ)
  field_simp

theorem Sharp.dilate {f : ℝ → ℝ} {c b : ℝ} (H : Sharp f c) (hb : 0 < b) :
    Sharp (fun R => f (b*R)) (c/b^(5/4:ℝ)) := by
  have scale : Tendsto (fun R : ℝ => b*R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hb).mpr tendsto_id
  unfold Sharp at H ⊢
  refine ((H.comp scale).div_const (b^(5/4:ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  change f (b*R)*(b*R)^(5/4:ℝ)/b^(5/4:ℝ) = _
  rw [Real.mul_rpow hb.le rp.le]
  have h := Real.rpow_pos_of_pos hb (5/4:ℝ)
  field_simp

/-- The input disk theorem, with its precise outside mask kept as
a parameter. Only the bounded rim error is needed to change masks. -/
structure DiskInput (T : ℝ → Set Site) (C d : ℝ) : Prop where
  positive : 0 < d
  rim : ∀ᶠ R in atTop, diskExit (R+C) ⊆ T R ∧ T R ⊆ diskExit (R-C)
  asymptotic : Sharp (fun R => weight (T R)) d

variable {T : ℝ → Set Site} {C d : ℝ}

theorem DiskInput.center (h : DiskInput T C d) : Sharp (fun R => weight (diskExit R)) d := by
  have lo := h.asymptotic.shift C
  have hi := h.asymptotic.shift (-C)
  have plus : Tendsto (fun R : ℝ => R+C) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have minus : Tendsto (fun R : ℝ => R+(-C)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [plus.eventually h.rim,eventually_gt_atTop (0:ℝ)] with R s rp
    exact mul_le_mul_of_nonneg_right (weight_mono (by
      simpa only [add_sub_cancel_right] using s.2)) (Real.rpow_nonneg rp.le _)
  filter_upwards [minus.eventually h.rim,eventually_gt_atTop (0:ℝ)] with R s rp
  exact mul_le_mul_of_nonneg_right (weight_mono (by
    simpa only [neg_add_cancel_right] using s.1)) (Real.rpow_nonneg rp.le _)

theorem DiskInput.control (h : DiskInput T C d) :
    ∀ᶠ R : ℝ in atTop,
      0 < weight (diskExit R) ∧
      (d/(2:ℝ)^(5/4:ℝ))/2 ≤ weight (exterior R)*R^(5/4:ℝ) ∧
      weight (exterior R)*R^(5/4:ℝ) ≤ d+1 := by
  have hc := h.center
  have low := hc.dilate (b := 2) (by norm_num)
  have high := hc.shift (-1)
  have pos := h.positive
  have small : 0 < d/(2:ℝ)^(5/4:ℝ) := by positivity
  unfold Sharp at hc low high
  filter_upwards [hc.eventually (eventually_gt_nhds pos),
    low.eventually (eventually_gt_nhds (half_lt_self small)),
    high.eventually (eventually_lt_nhds (show d < d+1 by linarith)),
    eventually_gt_atTop (0:ℝ)] with R hp hl hu rp
  have nn := Real.rpow_nonneg rp.le (5/4:ℝ)
  obtain ⟨le,ge⟩ := exterior_sandwich R
  rw [sub_eq_add_neg] at ge
  refine ⟨?_,hl.le.trans (mul_le_mul_of_nonneg_right (weight_mono le) nn),
    (mul_le_mul_of_nonneg_right (weight_mono ge) nn).trans hu.le⟩
  exact pos_of_mul_pos_left hp nn

end
end KiwiLean.R404.Triangular.Clock

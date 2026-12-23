import KiwiLean.R404.Dec23CriticalVolumeTailLower
/-! The previously proved genuine critical floor forces a positive, not merely nonnegative, limit. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem positive_true_critical_tail_limit {c cV:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (V:Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV)):0<cV:=by
  obtain ⟨b,bp,L⟩:=critical_finite_tail_lower_from_disk hc disk
  have P:b≤cV:=le_of_tendsto_of_tendsto tendsto_const_nhds V (by
    filter_upwards [L,eventually_gt_atTop (0:ℕ)] with n lo pos
    have H:0<(n:ℝ):=Nat.cast_pos.mpr pos
    calc b=(n:ℝ)^(5/91:ℝ)*(b*(n:ℝ)^(-(5/91:ℝ))):=by
           rw [Real.rpow_neg H.le];field_simp [(Real.rpow_pos_of_pos H (5/91:ℝ)).ne']
         _≤_:=mul_le_mul_of_nonneg_left lo (Real.rpow_nonneg H.le _))
  exact bp.trans_le P

#print axioms positive_true_critical_tail_limit
end KiwiLean.R404.Triangular.RecordCross
end

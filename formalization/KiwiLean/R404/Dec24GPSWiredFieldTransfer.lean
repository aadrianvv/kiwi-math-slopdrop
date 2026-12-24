import KiwiLean.R404.Dec24GPSMovingRimLoss

/-! Simultaneous control of all lattice sites in a finite moving observation frame. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm AreaAmplitude
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
open scoped ENNReal Topology BigOperators Classical

/-- All sites in a finite moving board are controlled at once. W may
depend on the mesh. No convergence of the optimizing site is assumed. -/
theorem whole_field_rounding_price {c η b : ℝ} (cp : 0<c) (ep : 0<η) (sup : UniformPrefactor c η)
    (bp : 0<b) {d a : ℝ} (dp : 0<d) (box : Tendsto (fun r : ℝ=>r^a*gpsAreaBox r) atTop (𝓝 d))
    (positive : ∀r :ℝ,0<r→0<gpsAreaBox r)
    (R : ℕ→ℝ) (o : ℕ→ℂ) (q : ℕ→Site) (grow : Tendsto R atTop atTop)
    (large : ∀j,32≤R j*b) (round : ∀j,dist (center (q j)) (o j)≤1)
    (W : ℕ→Finset Site) (central : ∀j,∀z∈W j,dist (center z) (o j)≤R j*b/4)
    (f : ℕ→Site→ℝ) (nn : ∀j,∀z∈W j,0≤f j z) {M : ℝ}
    (mass : ∀j, (∑ z∈W j, f j z) / (R j)^2 ≤ M) :
    Tendsto (fun j=>(∑ z∈W j, f j z*(siteLaw critical).real (physicalRimLoss (o j) (R j*b) (q j) z)) /
      ((R j)^2*gpsAreaBox (R j))) atTop (𝓝 0) := by
  let ν:=fun j z=>(siteLaw critical).real (physicalRimLoss (o j) (R j*b) (q j) z)
  have pick (j) := Finset.exists_max_image (insert (q j) (W j)) (ν j) (Finset.insert_nonempty _ _)
  choose best hb mb using pick
  have central' j : dist (center (best j)) (o j) ≤R j*b/4 := by
    rcases Finset.mem_insert.mp (hb j) with h|h
    · rw [h];exact (round j).trans (by linarith only [large j])
    · exact central j _ h
  have lim : Tendsto (fun j=>ν j (best j) / gpsAreaBox (R j)) atTop (𝓝 0) :=
    moving_rim_loss_at_gps_scale cp ep sup bp dp box positive R o q best grow large round central'
  have mlim : Tendsto (fun j => M*(ν j (best j)/gpsAreaBox (R j))) atTop (𝓝 0) :=by
    simpa only [mul_zero] using lim.const_mul M
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds mlim
  · filter_upwards [grow.eventually_gt_atTop 0] with j jp
    exact div_nonneg (Finset.sum_nonneg (fun z hz=>mul_nonneg (nn j z hz) measureReal_nonneg))
      (mul_nonneg (sq_nonneg _) (positive _ jp).le)
  · filter_upwards [grow.eventually_gt_atTop 0] with j jp
    have n : (∑ z∈W j, f j z*ν j z) ≤ (∑ z∈W j,f j z)*ν j (best j) := by
      rw [Finset.sum_mul];apply Finset.sum_le_sum
      exact fun z hz=>mul_le_mul_of_nonneg_left (mb j z (Finset.mem_insert_of_mem hz)) (nn j z hz)
    change (∑ z∈W j, f j z*ν j z)/_ ≤ _
    calc _ ≤ ((∑ z∈W j,f j z)*ν j (best j)) / ((R j)^2*gpsAreaBox (R j)) :=
           div_le_div_of_nonneg_right n (mul_nonneg (sq_nonneg _) (positive _ jp).le)
         _ = ((∑ z∈W j,f j z)/(R j)^2) * (ν j (best j)/gpsAreaBox (R j)) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mass j) (div_nonneg measureReal_nonneg (positive _ jp).le)

#print axioms whole_field_rounding_price
end KiwiLean.R404.Triangular.RecordCross
end


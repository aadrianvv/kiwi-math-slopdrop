import KiwiLean.R404.Dec24GPSLiteralAreaAmplitude
import KiwiLean.R398.PolygonAsymptotic

/-! R398's four-direction polygon for n=2 is the *actual* Cartesian square
in GPS §2.1. The original origin hexagon meeting the rim is trapped between
two centre-hit events differing by two lattice spacings. In particular no
comparison of square and disk two-point limits is needed on this route. -/
noncomputable section
namespace KiwiLean.R404.Triangular.AreaAmplitude
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
open scoped ENNReal Topology
namespace SquareFromRank16
open KiwiLean.R398

private theorem axes (x : KiwiLean.R398.Plane) (r : ℝ) :
    (∃ i : Dir 2, r < project (angle 2 i) x) ↔ r < max |x 0| |x 1| := by
  have e0 : project (angle 2 0) x = x 0 := by simp [project_coords,angle]
  have e1 : project (angle 2 1) x = x 1 := by simp [project_coords,angle]
  have e2 := project_opposite 2 (0 : Dir 2) x
  have e3 := project_opposite 2 (1 : Dir 2) x
  rw [show opposite 2 0 = 2 by decide,e0] at e2
  rw [show opposite 2 1 = 3 by decide,e1] at e3
  have le : (∀ i : Dir 2, project (angle 2 i) x ≤ r) ↔ max |x 0| |x 1| ≤ r := by
    constructor
    · intro h
      have u := h 0
      have v := h 1
      have s := h 2
      have t := h 3
      rw [e0] at u
      rw [e1] at v
      rw [e2] at s
      rw [e3] at t
      exact max_le (abs_le.mpr ⟨neg_le.mp s,u⟩) (abs_le.mpr ⟨neg_le.mp t,v⟩)
    · intro h i
      obtain ⟨s,t⟩ := max_le_iff.mp h
      obtain ⟨s,u⟩ := abs_le.mp s
      obtain ⟨t,v⟩ := abs_le.mp t
      have four : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +revert
      rcases four with rfl|rfl|rfl|rfl
      · exact e0.trans_le u
      · exact e1.trans_le v
      · exact e2.trans_le (neg_le.mpr s)
      · exact e3.trans_le (neg_le.mpr t)
  constructor
  · rintro ⟨i,hi⟩
    exact lt_of_not_ge (fun bad => (not_lt_of_ge (le.mpr bad i)) hi)
  · intro ht
    by_contra! h
    exact ht.not_ge (le.mp h)

theorem true_polygon_event {r : ℝ} (rp : 0 ≤ r) (ω : Config) :
    ω ∈ polygonHit 2 (fun _ => r) ↔ ∃ z ∈ originCluster ω, r < Clock.square (center z) := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨z,hz,large⟩ := hi
    have big := (axes (equilateral z) r).mp ⟨i,large⟩
    rcases (Set.mem_insert_iff.mp hz) with rfl|inside
    · have impossible : r < 0 := by simpa [equilateral_zero] using big
      exact False.elim (not_lt_of_ge rp impossible)
    · exact ⟨z,inside,big⟩
  · rintro ⟨z,inside,big⟩
    obtain ⟨i,large⟩ := (axes (equilateral z) r).mpr big
    exact mem_iUnion.mpr ⟨i,z,Set.mem_insert_of_mem _ inside,large⟩

private theorem square_add (a b : ℂ) : Clock.square (a+b) ≤ Clock.square a + Clock.square b := by
  apply max_le
  · exact (abs_add_le a.re b.re).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (abs_add_le a.im b.im).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Deterministic two-sided comparison between actual microscopic events,
not an assertion that the two shapes agree on the nose. -/
theorem square_bounds {r : ℝ} (hr : 2 < r) :
    criticalLaw.real (polygonHit 2 (fun _ => r)) ≤ gpsAreaBox r ∧
    gpsAreaBox r ≤ criticalLaw.real (polygonHit 2 (fun _ => r-2)) := by
  have rp : 0 < r := by linarith
  rw [gpsAreaBox_eq_exterior rp]
  constructor
  · apply measureReal_mono ?_ (measure_ne_top _ _)
    intro ω h
    obtain ⟨z,hz,large⟩ := (true_polygon_event rp.le ω).mp h
    exact ⟨z,hz,center z,center_tile _,large.le⟩
  · apply measureReal_mono ?_ (measure_ne_top _ _)
    rintro ω ⟨z,hz,w,wt,large⟩
    apply (true_polygon_event (by linarith) ω).mpr
    refine ⟨z,hz,?_⟩
    have near : Clock.square (w-center z) ≤ 1 :=
      (Clock.square_le_norm _).trans (by simpa only [dist_eq_norm] using tile_bound wt)
    have add := square_add (w-center z) (center z)
    rw [sub_add_cancel] at add
    linarith only [near,large,add]

private theorem shift_two {f : ℝ → ℝ} {a c : ℝ}
    (h : Tendsto (fun r : ℝ => r^a*f r) atTop (𝓝 c)) :
    Tendsto (fun r : ℝ => r^a*f (r-2)) atTop (𝓝 c) := by
  have shift : Tendsto (fun r : ℝ => r-2) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-2:ℝ) tendsto_id
  have err : Tendsto (fun r : ℝ => (2:ℝ)*r⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (2:ℝ)
  have ratio : Tendsto (fun r : ℝ => (r-2)/r) atTop (𝓝 1) := by
    have q := (tendsto_const_nhds (x := (1:ℝ))).sub err
    rw [sub_zero] at q
    apply q.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    field_simp [rp.ne']
  have pow : Tendsto (fun r : ℝ => ((r-2)/r)^a) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using ratio.rpow_const (p:=a) (Or.inl one_ne_zero)
  have q := (h.comp shift).div pow one_ne_zero
  rw [div_one] at q
  apply q.congr'
  filter_upwards [eventually_gt_atTop (2:ℝ)] with r big
  have rp : 0 < r := by linarith
  have sp : 0 < r-2 := sub_pos.mpr big
  change (r-2)^a*f (r-2) / (((r-2)/r)^a) = r^a*f (r-2)
  rw [Real.div_rpow sp.le rp.le]
  field_simp [(Real.rpow_pos_of_pos sp a).ne',(Real.rpow_pos_of_pos rp a).ne']

/-- The constant is exactly the coefficient of R398's four-direction
unit square, not an unspecified comparator for the GPS normalization. -/
theorem original_gps_area_amplitude (A : PolygonAsymptotic criticalLaw) :
    0 < A.coefficient 2 (fun _ => 1) ∧ Tendsto (fun r : ℝ => r^oneArmExponent*gpsAreaBox r)
        atTop (𝓝 (A.coefficient 2 (fun _ => 1))) := by
  refine ⟨A.square_pos,tendsto_of_tendsto_of_tendsto_of_le_of_le' A.square_tendsto
    (shift_two (f:= fun r : ℝ => criticalLaw.real (polygonHit 2 (fun _ => r))) A.square_tendsto) ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop (2:ℝ)] with r hr
    exact mul_le_mul_of_nonneg_left (square_bounds hr).1 (Real.rpow_nonneg (by linarith) _)
  · filter_upwards [eventually_gt_atTop (2:ℝ)] with r hr
    exact mul_le_mul_of_nonneg_left (square_bounds hr).2 (Real.rpow_nonneg (by linarith) _)

#print axioms true_polygon_event
#print axioms square_bounds
#print axioms original_gps_area_amplitude
end SquareFromRank16
end KiwiLean.R404.Triangular.AreaAmplitude
end

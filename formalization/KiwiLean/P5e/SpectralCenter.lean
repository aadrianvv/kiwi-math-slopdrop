import KiwiLean.P5e.SpectralSphere
import KiwiLean.P5e.SpectralExit

/-! Exact centered spherical exit law on canonical paths. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory ProbabilityTheory Filter Set Metric KiwiLean.P5d RestartD
open scoped ENNReal NNReal Topology Classical
noncomputable section

variable {d : ℕ} [Nonempty (Fin d)] {r : ℝ}

def north (d : ℕ) [Nonempty (Fin d)] : Surface (Euclid d) :=
  Classical.choice (Set.nonempty_coe_sort.mpr
    (NormedSpace.sphere_nonempty.mpr (zero_le_one : (0:ℝ) ≤ 1)))

def unit (z : Euclid d) : Surface (Euclid d) :=
  ⟨if z ∈ sphere (0:Euclid d) 1 then z else (north d).val,by
    split
    · assumption
    · exact (north d).property⟩

theorem unit_meas : Measurable (unit (d := d)) :=
  (Measurable.ite isClosed_sphere.measurableSet measurable_id measurable_const).subtype_mk

def dir (r : ℝ) (x : Path d) :=
  unit (r⁻¹ • toEuclidean d (x (radius d r x).toNNReal))

theorem dir_legal (r : ℝ) : Legal (radius d r) (dir (d := d) r) := by
  have hh := legal_position (radius_stop d r)
  refine ⟨unit_meas.comp (((toEuclidean d).continuous.measurable.comp hh.1).const_smul r⁻¹),fun x y hx he ↦ ?_⟩
  unfold dir
  rw [show x (radius d r x).toNNReal = y (radius d r y).toNNReal from hh.2 x y hx he]

theorem dir_eq (hr : 0 < r) {x : Path d} (hx : radius d r x ≠ ∞) :
    (dir r x).val = r⁻¹ • toEuclidean d (x (radius d r x).toNNReal) := by
  have ht : ‖toEuclidean d (x (radius d r x).toNNReal)‖ = r :=
    hit_mem (shell_closed d r) hx
  refine ite_eq_left ?_
  rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (by positivity),ht,
    inv_mul_cancel₀ hr.ne']

theorem dir_post (hr : 0 < r) (T : Rot d) {x : Path d} (hx : radius d r x ≠ ∞) :
    (dir r (post T x)).val = T (dir r x).val := by
  rw [dir_eq hr (show radius d r (post T x) ≠ ∞ by rw [radius_post]; exact hx),
    dir_eq hr hx,radius_post,map_smul,← lift_apply]
  rfl

theorem dir_law (hr : 0 < r) :
    (brown d).map (dir r) = angle (Euclid d) := by
  have hm := (dir_legal (d := d) r).1
  let : IsProbabilityMeasure ((brown d).map (dir r)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]⟩
  apply identify
  intro T x y ht ε _
  rw [Measure.map_apply hm measurableSet_ball,Measure.map_apply hm measurableSet_ball]
  have he : brown d (post T ⁻¹' (dir r ⁻¹' ball y ε)) = brown d (dir r ⁻¹' ball y ε) := by
    rw [← Measure.map_apply (post_cont T ℝ≥0).measurable
      (measurableSet_ball.preimage hm),brown,path_post]
  refine Eq.trans (measure_congr ?_) he
  filter_upwards [finite hr] with w hw
  apply propext
  change dist (dir r w).val x.val < ε ↔ dist (dir r (post T w)).val y.val < ε
  rw [dir_post hr T hw,← ht,T.isometry.dist_eq]

#print axioms dir_law
end
end KiwiLean.P5e.Cone.Caps

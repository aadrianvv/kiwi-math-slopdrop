import KiwiLean.R404.RingRoughCoupledSnapshot
import KiwiLean.R404.CorridorRead
import KiwiLean.R404.FourShells
import KiwiLean.R404.Dec25CorridorSparseObstruction

/-! A uniform error estimate for both rows of actual corridor gates.
Both colours are covered by one balanced four-arm obstruction at each
cell. Its cost after summation decays as the fourth root of the mesh
ratio. The one-site bound, rather than a sharp prefactor, suffices. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set Filter MeasureTheory Real ArmMenger
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology Classical

def badRow (n r h : ℕ) : Set Config :=
  ⋃ i : {i // i ∈ row n r ∪ row (2*n) r}, phaseEvent 2 i.val (2*r+2) h

theorem bad_row_measurable (n r h : ℕ) : MeasurableSet (badRow n r h) := by
  apply MeasurableSet.iUnion
  intro i
  have read : ReadsColors (boxAround i.val h) (phaseEvent 2 i.val (2*r+2) h) :=
    fun ω ν eq => shell_reads _ _ _ _ ω ν (fun _ hx => eq hx.1)
  exact read.measurableSet (finite_boxAround ..)

theorem row_good {n r h : ℕ} {u v : Config} (clear : u ∉ badRow n r h)
    (same : ∀ i ∈ row n r ∪ row (2*n) r, EqOn u v (boxAround i h)) : good n r h v := by
  intro i hi b armed
  apply clear
  refine mem_iUnion.mpr ⟨⟨i,hi⟩,?_⟩
  apply (shell_reads 2 i (2*r+2) h u v (fun _ hx => same _ hi hx.1)).mpr
  cases b
  · exact (flip_balanced ..).mp armed
  exact armed

theorem row_cost_vanish (K : ℝ) :
    Tendsto (fun m : ℕ => 24*(32*(m:ℝ))*(K*(4/(m:ℝ))^(5/4:ℝ))) atTop (𝓝 0) := by
  have decay := (tendsto_rpow_neg_atTop (show (0:ℝ)<1/4 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lim := decay.const_mul (24*32*K*4^(5/4:ℝ))
  rw [mul_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m mp
  dsimp only [Function.comp_apply]
  have pos : 0 < (m:ℝ) := by exact_mod_cast mp
  rw [Real.div_rpow (by norm_num : (0:ℝ)≤4) pos.le,
     show (5/4:ℝ) = 1+1/4 by norm_num,Real.rpow_add pos,Real.rpow_one,Real.rpow_neg pos.le]
  field_simp

theorem sparse_rows (charts : DomainCharts) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (siteLaw critical).real (badRow (32*m) r (m*r)) ≤ ε := by
  obtain ⟨d,dp,order⟩ := PivotalAngle.disk_order charts
  obtain ⟨K,kp,pay⟩ := Shore.balanced_four dp order
  filter_upwards [eventually_ge_atTop (4:ℕ),(row_cost_vanish K).eventually_lt_const ep]
    with m big small
  intro r rp
  have step : 2*r+2 ≤ m*r := by have := Nat.mul_le_mul_right r big; omega
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have pos : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  let A := row (32*m) r ∪ row (2*(32*m)) r
  have count : (A.card:ℝ) ≤ 24*(32*(m:ℝ)) := by
    have card := (Finset.card_union_le ..).trans (Nat.add_le_add (row_size (32*m) r) (row_size (2*(32*m)) r))
    exact_mod_cast (show A.card ≤ 24*(32*m) by unfold A; omega)
  have val : 0 ≤ K*(4/(m:ℝ))^(5/4:ℝ) := mul_nonneg (zero_le_one.trans kp) (by positivity)
  refine (finite_gate_mass critical A (2*r+2) (m*r) ?_).trans
    ((mul_le_mul_of_nonneg_right count val).trans small.le)
  intro x _
  refine (pay x _ _ (by omega) step).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) (zero_le_one.trans kp))
  push_cast
  field_simp
  have rr : 1 ≤ (r:ℝ) := by exact_mod_cast rp
  linarith

#print axioms sparse_rows
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor

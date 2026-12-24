import KiwiLean.R404.Dec23CartesianOneArmMeasure
/-! An actual half-open Cartesian terminal grid. The cell-hit radius is
of order b³R, while its *fixed* critical arm gate has order bR. Every old
measurement annulus and terminal is a deterministic Euclidean window. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical

def cartesianTileIndex (h:ℝ)(z:Site):Fin 2→ℤ:=
  fun i=>⌊(equilateral z) i/(2*h)⌋

def cartesianTileCenter (h:ℝ)(k:Fin 2→ℤ):PhysicalPlane:=
  WithLp.toLp 2 (fun i=>(k i:ℝ)*(2*h)+h)

theorem site_in_own_cartesian_tile {h:ℝ}(hp:0<h)(z:Site):
    z∈cartesianHalfOpen (cartesianTileCenter h (cartesianTileIndex h z)) h:=by
  intro i
  let x:ℝ:=(equilateral z) i
  let k:ℤ:=⌊x/(2*h)⌋
  have two:0<2*h:=by positivity
  have L:(k:ℝ)*(2*h)≤x:=(le_div_iff₀ two).mp (Int.floor_le _)
  have U:x<((k:ℝ)+1)*(2*h):=(div_lt_iff₀ two).mp (Int.lt_floor_add_one _)
  change (k:ℝ)*(2*h)+h-h≤x ∧ x<(k:ℝ)*(2*h)+h+h
  constructor <;> linarith only [L,U]

theorem same_tile_in_axial_cell {h:ℝ}(hp:0<h)(k:Fin 2→ℤ){z y:Site}
    (Z:z∈cartesianHalfOpen (cartesianTileCenter h k) h)(Y:y∈cartesianHalfOpen (cartesianTileCenter h k) h)
    {s:ℕ}(range:8*h≤((s-1:ℕ):ℝ)):y∈boxAround z (s-1):=by
  have A (i:Fin 2):|(equilateral z) i-(equilateral y) i|≤2*h:=by
    obtain ⟨zl,zu⟩:=Z i
    obtain ⟨yl,yu⟩:=Y i
    exact abs_le.mpr ⟨by linarith only [yu,zl],by linarith only [zu,yl]⟩
  have H (i:Fin 2):((equilateral z) i-(equilateral y) i)^2≤(2*h)^2:=by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (A i) 2
  have E:dist (equilateral z) (equilateral y)^2=
      ((equilateral z) 0-(equilateral y) 0)^2+((equilateral z) 1-(equilateral y) 1)^2:=by
    rw [dist_eq_norm,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
    simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  have small:dist (equilateral z) (equilateral y)≤4*h:=by
    by_contra! lower
    have big:=pow_le_pow_left₀ (by positivity:0≤4*h) lower.le 2
    nlinarith only [H 0,H 1,E,big,sq_pos_of_pos hp]
  have rad:(latticeDist z y:ℝ)≤2*dist (equilateral z) (equilateral y):=by
    rw [dist_comm (equilateral z),dist_eq_norm,←equilateral_sub_eq]
    exact latticeRadius_le_twice_euclidean (y-z)
  change latticeDist z y≤s-1
  exact_mod_cast (show (latticeDist z y:ℝ)≤((s-1:ℕ):ℝ) from by linarith only [rad,small,range])

theorem mesh_tile_gate_and_hit {h B:ℝ}(hp:0<h)(big:32≤B)(small:h≤B/32){s:ℕ}
    (within:8*h≤((s-1:ℕ):ℝ))(z:Site)(v:ArmLabels):
    let c:=cartesianTileCenter h (cartesianTileIndex h z)
    z∈cartesianHalfOpen c h ∧ cartesianHalfOpen c h⊆boxAround z (s-1) ∧
      (v∈siteArmFlag critical (7*B/4) z→firstRimGate (cartesianCell c B) v z) ∧
      (firstRimGate (cartesianCell c B) v z→v∈siteArmFlag critical ((7*B/4)/2) z):=by
  let c:=cartesianTileCenter h (cartesianTileIndex h z)
  have own:=site_in_own_cartesian_tile hp z
  have loc:z∈cartesianHalfOpen c (B/32):=by
    intro i
    exact ⟨by linarith only [(own i).1,small],by linarith only [(own i).2,small]⟩
  exact ⟨own,fun _ y=>same_tile_in_axial_cell hp _ own y within,critical_cartesian_one_arm_gate big loc v⟩

#print axioms site_in_own_cartesian_tile
#print axioms same_tile_in_axial_cell
#print axioms mesh_tile_gate_and_hit
end KiwiLean.R404.Triangular.RecordCross
end

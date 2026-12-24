import KiwiLean.S0006.VariableGauge
import KiwiLean.S0006.Coordinates

/-! Exact Euclidean section-radius formula for the original near-critical
hourglass family. This file does not establish the probabilistic asymptotics. -/
namespace KiwiLean.S0006
open Set WithLp MeasureTheory
set_option linter.unusedSectionVars false

noncomputable def crossRoot (α z : ℝ) : ℝ := (1+Real.sqrt (1+4*α*z^2))/2
noncomputable def crossRadiusSq (α z : ℝ) : ℝ :=
  1+(2*α-1)*z^2-4*α^2*z^4/(1+Real.sqrt (1+4*α*z^2))^2

lemma crossRoot_ge_one (α z : ℝ) (ha : 0≤α) : 1≤crossRoot α z := by
  have hn : 1≤1+4*α*z^2 := by nlinarith [mul_nonneg ha (sq_nonneg z)]
  have hs : 1≤Real.sqrt (1+4*α*z^2) := by
    simpa using Real.sqrt_le_sqrt hn
  unfold crossRoot
  linarith

lemma crossRoot_equation (α z : ℝ) (ha : 0≤α) :
    (crossRoot α z)^2-crossRoot α z=α*z^2 := by
  have hn : 0≤1+4*α*z^2 := by nlinarith [mul_nonneg ha (sq_nonneg z)]
  unfold crossRoot
  nlinarith [Real.sq_sqrt hn]

lemma crossRoot_le_iff (α z r : ℝ) (ha : 0≤α) (hr : 0≤r) :
    r≤crossRoot α z ↔ r^2-r-α*z^2≤0 := by
  have hR := crossRoot_ge_one α z ha
  have he := crossRoot_equation α z ha
  constructor
  · intro h
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (show 0≤r+crossRoot α z-1 by linarith)
    nlinarith
  · intro h
    by_contra! hbad
    have hh := mul_pos (sub_pos.mpr hbad) (show 0<r+crossRoot α z-1 by linarith)
    nlinarith

lemma crossRadiusSq_eq (α z : ℝ) (ha : 0≤α) :
    crossRadiusSq α z = (crossRoot α z)^2-z^2 := by
  let s := Real.sqrt (1+4*α*z^2)
  have hs : s^2=1+4*α*z^2 := Real.sq_sqrt (by nlinarith [mul_nonneg ha (sq_nonneg z)])
  have hsp : 0<1+s := by dsimp [s]; positivity
  have hfactor : (s-1)*(1+s)=4*α*z^2 := by nlinarith
  have hdiv : 4*α*z^2/(1+s)=s-1 := (div_eq_iff hsp.ne').mpr (by linarith)
  have hsq : 4*α^2*z^4/(1+s)^2=(s-1)^2/4 := by
    have hh := congrArg (fun t : ℝ => t^2/4) hdiv
    rw [div_pow] at hh
    convert hh using 1
    ring
  change 1+(2*α-1)*z^2-4*α^2*z^4/(1+s)^2=((1+s)/2)^2-z^2
  rw [hsq]
  nlinarith

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem crossover_slice_iff (α z : ℝ) (ha : 0≤α) (y : F) :
    paramGauge α (axial (axis F)) (toLp 2 (z,y))≤1 ↔ ‖y‖^2≤crossRadiusSq α z := by
  let x := toLp 2 (z,y)
  let r := ‖x‖
  have hr : 0≤r := norm_nonneg _
  have hx : axial (axis F) x=z := axial_coord (z,y)
  have hnorm : r^2=z^2+‖y‖^2 := coord_norm_sq (z,y)
  have hR := crossRoot_ge_one α z ha
  have hrad := crossRadiusSq_eq α z ha
  have hiff : paramGauge α (axial (axis F)) x≤1 ↔ r≤crossRoot α z := by
    by_cases hz : r=0
    · have hzero : x=0 := norm_eq_zero.mp hz
      simp [hzero,hz,show 0≤crossRoot α z by linarith]
    · have hp : 0<r := lt_of_le_of_ne hr (Ne.symm hz)
      rw [crossRoot_le_iff α z r ha hr]
      change ‖x‖-α*(axial (axis F) x)^2/‖x‖≤1 ↔ _
      rw [hx]
      change r-α*z^2/r≤1 ↔ _
      constructor
      · intro h
        have hh : r-1≤α*z^2/r := by linarith
        have := (le_div_iff₀ hp).mp hh
        nlinarith
      · intro h
        have hh : (r-1)*r≤α*z^2 := by nlinarith
        have := (le_div_iff₀ hp).mpr hh
        linarith
  change paramGauge α (axial (axis F)) x≤1 ↔ _
  rw [hiff,hrad,←sq_le_sq₀ hr (show 0≤crossRoot α z by linarith),hnorm]
  constructor <;> intro hh <;> linarith

lemma crossRadiusSq_alt (α z : ℝ) (ha : 0≤α) :
    crossRadiusSq α z = crossRoot α z-(1-α)*z^2 := by
  rw [crossRadiusSq_eq α z ha]
  nlinarith [crossRoot_equation α z ha]

theorem crossover_nonempty_iff (α z : ℝ) (ha : 0≤α) (ha1 : α<1) :
    0≤crossRadiusSq α z ↔ |z|≤1/(1-α) := by
  rw [crossRadiusSq_eq α z ha]
  have hR := crossRoot_ge_one α z ha
  have he : z^2=|z|^2 := (sq_abs z).symm
  rw [he, sub_nonneg, sq_le_sq₀ (abs_nonneg z) (show 0≤crossRoot α z by linarith)]
  rw [crossRoot_le_iff α z |z| ha (abs_nonneg z), le_div_iff₀ (sub_pos.mpr ha1)]
  rw [←he]
  by_cases hz : z=0
  · simp [hz]
  · have hp := abs_pos.mpr hz
    have hz2 : z^2=|z| * |z| := by rw [he,pow_two]
    rw [hz2]
    constructor
    · intro h
      by_contra! hbad
      have hh := mul_pos hp (sub_pos.mpr hbad)
      nlinarith
    · intro h
      have hh := mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr h)
      nlinarith

theorem crossover_radius_completed_square (α z : ℝ) (ha : 0<α) (ha1 : α<1) :
    crossRadiusSq α z = 1/(4*α*(1-α)) -
      (1-α)/(4*α)*(Real.sqrt (1+4*α*z^2)-α/(1-α))^2 := by
  let s := Real.sqrt (1+4*α*z^2)
  have hs : s^2=1+4*α*z^2 := Real.sq_sqrt (by nlinarith [mul_nonneg ha.le (sq_nonneg z)])
  rw [crossRadiusSq_alt α z ha.le]
  change (1+s)/2-(1-α)*z^2 = _
  change (1+s)/2-(1-α)*z^2 = 1/(4*α*(1-α))-(1-α)/(4*α)*(s-α/(1-α))^2
  field_simp [ha.ne', (sub_pos.mpr ha1).ne']
  linear_combination 2*(1-α)^2 * hs

theorem crossover_radius_max (α z : ℝ) (ha : 0<α) (ha1 : α<1) :
    crossRadiusSq α z ≤ 1/(4*α*(1-α)) := by
  rw [crossover_radius_completed_square α z ha ha1]
  exact sub_le_self _ (mul_nonneg (by positivity) (sq_nonneg _))

noncomputable def crossWaistEdge (α : ℝ) : ℝ :=
  Real.sqrt ((2*α-1)/(4*α*(1-α)^2))

theorem crossover_max_attained (α : ℝ) (ha : 1/2<α) (ha1 : α<1) :
    crossRadiusSq α (crossWaistEdge α) = 1/(4*α*(1-α)) := by
  have ha0 : 0<α := by linarith
  have hb : 0<1-α := by linarith
  have harg : 0≤(2*α-1)/(4*α*(1-α)^2) := div_nonneg (by linarith) (by positivity)
  have he : (crossWaistEdge α)^2=(2*α-1)/(4*α*(1-α)^2) := Real.sq_sqrt harg
  have hh : 1+4*α*(crossWaistEdge α)^2=(α/(1-α))^2 := by
    rw [he]
    field_simp [ha0.ne',hb.ne']
    ring
  rw [crossover_radius_completed_square α _ ha0 ha1,hh,Real.sqrt_sq (div_nonneg ha0.le hb.le)]
  simp

#print axioms crossover_max_attained
#print axioms crossover_slice_iff
#print axioms crossover_radius_max
end KiwiLean.S0006

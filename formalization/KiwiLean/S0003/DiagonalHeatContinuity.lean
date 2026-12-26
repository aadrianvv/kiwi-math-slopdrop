import KiwiLean.S0003.ResolventDiagonalHeat
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace KiwiLean.S0003
open Filter
open scoped NNReal ENNReal Topology
noncomputable section
variable {ι : Type*} {E : ι→Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Strong continuity at time zero of the diagonal heat action on the actual
ℓ² Hilbert sum; no finite degree or spectral gap assumption. Dominated
convergence is applied to the squares of the coordinate differences. -/
theorem diagonalHeat_at_zero (rate : ι→ℝ) (hr : ∀ i,0≤rate i) (x : lp E 2) :
    Tendsto (fun t : ℝ≥0=>diagonalHeat rate hr t x) (𝓝 0) (𝓝 x) := by
  let D := fun (t : ℝ≥0) (i : ι) => ‖((diagonalHeat rate hr t x)-x) i‖^2
  have hx : Summable (fun i=>‖x i‖^2) := by
    have H := (lp.memℓp x).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)
    norm_num [Real.rpow_two] at H
    exact H
  have HD (t : ℝ≥0) (i : ι) : ‖D t i‖≤‖x i‖^2 := by
    have hpos : 0≤Real.exp (-(rate i)*(t:ℝ)) := (Real.exp_pos _).le
    have hle : Real.exp (-(rate i)*(t:ℝ))≤1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr i)) t.property)
    have hb : |Real.exp (-(rate i)*(t:ℝ))-1|≤1 := by rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
    change ‖‖Real.exp (-(rate i)*(t:ℝ)) • x i-x i‖^2‖≤‖x i‖^2
    rw [show Real.exp (-(rate i)*(t:ℝ)) • x i-x i = (Real.exp (-(rate i)*(t:ℝ))-1) • x i by rw [sub_smul,one_smul], norm_smul]
    rw [Real.norm_eq_abs (Real.exp (-(rate i)*(t:ℝ))-1)]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (by positivity) _ 2
    simpa using mul_le_mul_of_nonneg_right hb (norm_nonneg (x i))
  have Hlim (i : ι) : Tendsto (fun t : ℝ≥0=>D t i) (𝓝 0) (𝓝 (0:ℝ)) := by
    have hC : Continuous (fun t : ℝ≥0=>‖Real.exp (-(rate i)*(t:ℝ)) • x i-x i‖^2) := by fun_prop
    change Tendsto (fun t : ℝ≥0=>‖Real.exp (-(rate i)*(t:ℝ)) • x i-x i‖^2) (𝓝 0) (𝓝 (0:ℝ))
    simpa using (hC.continuousAt (x:=0)).tendsto
  have H := tendsto_tsum_of_dominated_convergence hx Hlim (Eventually.of_forall HD)
  have hn : Tendsto (fun t : ℝ≥0=>‖diagonalHeat rate hr t x-x‖^2) (𝓝 0) (𝓝 (0:ℝ)) := by
    have E (t : ℝ≥0) : ‖diagonalHeat rate hr t x-x‖^2=∑' i,D t i := by
      have H := lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) (diagonalHeat rate hr t x-x)
      norm_num [Real.rpow_two] at H
      exact H
    simpa only [←E,tsum_zero] using H
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have L := (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.comp hn
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using L

#print axioms diagonalHeat_at_zero
end
end KiwiLean.S0003

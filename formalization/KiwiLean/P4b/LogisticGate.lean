import KiwiLean.P4b.SmoothTest
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! A sequence of smooth lower-orthant gates, converging also at ties. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory Real
open scoped Topology
noncomputable section

def gate (n : ℕ) (x : ℝ) : ℝ := (1 + exp ((n:ℝ)^2 * x - n))⁻¹

def slope (n : ℕ) (x : ℝ) : ℝ := (n:ℝ)^2 * (gate n x - 1)

lemma gate_pos (n : ℕ) (x : ℝ) : 0 < gate n x := by unfold gate; positivity

lemma gate_le (n : ℕ) (x : ℝ) : gate n x ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (exp_pos _).le)

lemma gate_cont (n : ℕ) : Continuous (gate n) := by
  refine Continuous.inv₀ ?_ (fun _ ↦ by positivity)
  fun_prop

lemma slope_cont (n : ℕ) : Continuous (slope n) :=
  continuous_const.mul ((gate_cont n).sub continuous_const)

lemma slope_nonpos (n : ℕ) (x : ℝ) : slope n x ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (gate_le n x))

lemma slope_bound (n : ℕ) (x : ℝ) : |slope n x| ≤ (n:ℝ)^2 := by
  rw [abs_of_nonpos (slope_nonpos n x),slope]
  nlinarith only [mul_nonneg (sq_nonneg (n:ℝ)) (gate_pos n x).le]

lemma gate_deriv (n : ℕ) (x : ℝ) : HasDerivAt (gate n) (slope n x * gate n x) x := by
  have h := ((((hasDerivAt_id' x).const_mul ((n:ℝ)^2)).sub_const (n:ℝ)).exp.const_add 1).inv
    (by positivity)
  convert! h using 1
  unfold slope gate
  field_simp
  ring

lemma gate_tendsto (x : ℝ) :
    Tendsto (fun n ↦ gate n x) atTop (𝓝 (if x ≤ 0 then 1 else 0)) := by
  have hn : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  split_ifs with hx
  · have hm : Tendsto (fun n : ℕ ↦ (n:ℝ)^2 * x - n) atTop atBot := by
      refine tendsto_atBot_mono (f := fun n : ℕ ↦ -(n:ℝ)) (fun n ↦ ?_) (tendsto_neg_atTop_atBot.comp hn)
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (n:ℝ)) hx]
    simpa [gate] using (((tendsto_exp_atBot.comp hm).const_add 1).inv₀ (by norm_num))
  · have hp : Tendsto (fun n : ℕ ↦ (n:ℝ)^2 * x - n) atTop atTop := by
      refine (hn.atTop_mul_atTop₀ ((hn.atTop_mul_const (not_le.mp hx)).atTop_add
        (tendsto_const_nhds (x := (-1:ℝ))))).congr ?_
      exact fun n ↦ by ring
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_const_nhds (x := (1:ℝ))).add_atTop (tendsto_exp_atTop.comp hp))

#print axioms gate_deriv
#print axioms gate_tendsto
end
end KiwiLean.P4b.Gauss

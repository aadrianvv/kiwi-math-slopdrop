module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0512

noncomputable def high (d l : ℝ) : ℝ := l + d

noncomputable def denom (d l : ℝ) : ℝ := l ^ 2 + high d l ^ 2

noncomputable def dualA (d l : ℝ) : ℝ := (d + 2 * l ^ 2) / denom d l

noncomputable def dualC (d l : ℝ) : ℝ := 2 * l ^ 2 / denom d l

noncomputable def pairPrior (d l : ℝ) : ℝ :=
  2 * l * high d l / (l + high d l)

theorem one_sub_dualC_mul_denom (d l : ℝ) (hM : denom d l ≠ 0) :
    (1 - dualC d l) * denom d l = d * (2 * l + d) := by
  unfold dualC denom high at *
  field_simp
  ring

theorem capped_dual_identity {d l y : ℝ} (hy : y ≠ 0) (hyd : y + d ≠ 0)
    (hM : denom d l ≠ 0) :
    dualA d l + (dualC d l / 2 - 1) * (1 - y - d) / (y + d) +
        (dualC d l / 2) * (1 - y) / y - 1 =
      d * (y - l) ^ 2 / (denom d l * y * (y + d)) := by
  unfold dualA dualC denom high at *
  field_simp
  ring

theorem pairPrior_dual_eq {d l : ℝ} (hh : high d l ≠ 0)
    (hlh : l + high d l ≠ 0) (hM : denom d l ≠ 0) :
    dualA d l * pairPrior d l + dualC d l * (1 - pairPrior d l) =
      pairPrior d l / high d l := by
  unfold dualA dualC pairPrior denom high at *
  field_simp
  ring

end KiwiLean.S0512

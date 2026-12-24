import KiwiLean.R400.FixedPseudohyperbolicCenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Actual factor data transport through the minimizing disk automorphism

The exact difference formula for the inverse disk move supplies one
nowhere-zero holomorphic factor for each marked coordinate. This
works for both separated and coincident 1-points, so both analytic
orders survive without asking for a new multiplicity premise.
-/

namespace KiwiLean.R400.FixedCenteredFactorTransport

open Complex Set Metric
open scoped ComplexConjugate
open FixedMarkedFactorization FixedPseudohyperbolicCenter FixedCountAttainment

noncomputable section

structure UnitFactorData (f : ℂ→ℂ) (a b c : ℂ) (U V : ℂ→ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f (ball (0:ℂ) 1)
  markA : ‖a‖<1
  markB : ‖b‖<1
  markC : ‖c‖<1
  factors : SeparatedFactors 1 f a b c U V

def centeredUnitFactor (k a z : ℂ) : ℂ := (1-conj k*a)/(1+conj k*z)

private theorem centered_denom {k z : ℂ} (hk : ‖k‖<1) (hz : ‖z‖<1) :
    1+conj k*z≠0 := by
  have d := diskMove_denom (c:=-k) (by simpa only [norm_neg]) hz
  simpa only [map_neg,neg_mul,sub_neg_eq_add] using d

private theorem centered_unit_analytic {k a z : ℂ} (hk : ‖k‖<1) (hz : ‖z‖<1) :
    AnalyticAt ℂ (centeredUnitFactor k a) z :=
  analyticAt_const.div (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) (centered_denom hk hz)

private theorem centered_unit_ne_zero {k a z : ℂ} (hk : ‖k‖<1) (ha : ‖a‖<1) (hz : ‖z‖<1) :
    centeredUnitFactor k a z≠0 := div_ne_zero (diskMove_denom hk ha) (centered_denom hk hz)

theorem inverse_diskMove_sub_mark {k a z : ℂ}
    (hk : ‖k‖<1) (ha : ‖a‖<1) (hz : ‖z‖<1) :
    diskMove (-k) z-a=(z-diskMove k a)*centeredUnitFactor k a z := by
  have d := centered_denom hk hz
  have e := diskMove_denom hk ha
  simp only [diskMove,centeredUnitFactor,sub_neg_eq_add,map_neg,neg_mul]
  apply mul_right_cancel₀ d
  rw [sub_mul,div_mul_cancel₀ _ d, mul_assoc (z-(a-k)/(1-conj k*a)),
    div_mul_cancel₀ _ d,sub_mul,div_mul_cancel₀ _ e]
  ring

theorem unit_factor_data_centered {f U V : ℂ→ℂ} {a b c k : ℂ}
    (data : UnitFactorData f a b c U V) (hk : ‖k‖<1) :
    UnitFactorData (fun z => f (diskMove (-k) z)) (diskMove k a) (diskMove k b) (diskMove k c)
      (fun z => centeredUnitFactor k a z*U (diskMove (-k) z))
      (fun z => centeredUnitFactor k b z*centeredUnitFactor k c z*V (diskMove (-k) z)) := by
  have kneg : ‖-k‖<1 := by simpa only [norm_neg]
  have nz (z : ℂ) (hz : z∈ball (0:ℂ) 1) : ‖z‖<1 := by
    simpa only [mem_ball,dist_zero_right] using hz
  have map (z : ℂ) (hz : z∈ball (0:ℂ) 1) : diskMove (-k) z∈ball (0:ℂ) 1 :=
    mem_ball.mpr (by rw [dist_zero_right]; exact diskMove_norm_lt kneg (nz z hz))
  have ana (z : ℂ) (hz : z∈ball (0:ℂ) 1) : AnalyticAt ℂ (diskMove (-k)) z :=
    diskMove_analyticAt kneg (nz z hz)
  refine ⟨fun z hz => (data.analytic _ (map z hz)).comp (ana z hz),
    diskMove_norm_lt hk data.markA,diskMove_norm_lt hk data.markB,diskMove_norm_lt hk data.markC,
    ?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    exact (centered_unit_analytic hk (nz z hz)).mul ((data.factors.UAnalytic _ (map z hz)).comp (ana z hz))
  · intro z hz
    exact ((centered_unit_analytic hk (nz z hz)).mul (centered_unit_analytic hk (nz z hz))).mul
      ((data.factors.VAnalytic _ (map z hz)).comp (ana z hz))
  · intro z hz
    exact mul_ne_zero (centered_unit_ne_zero hk data.markA (nz z hz)) (data.factors.UNotZero _ (map z hz))
  · intro z hz
    exact mul_ne_zero (mul_ne_zero (centered_unit_ne_zero hk data.markB (nz z hz))
      (centered_unit_ne_zero hk data.markC (nz z hz))) (data.factors.VNotZero _ (map z hz))
  · intro z hz
    rw [data.factors.atZero _ (map z hz),inverse_diskMove_sub_mark hk data.markA (nz z hz)]
    ring
  · intro z hz
    rw [data.factors.atOne _ (map z hz),inverse_diskMove_sub_mark hk data.markB (nz z hz),
      inverse_diskMove_sub_mark hk data.markC (nz z hz)]
    ring

end
end KiwiLean.R400.FixedCenteredFactorTransport

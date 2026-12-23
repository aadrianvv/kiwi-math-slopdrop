import KiwiLean.R404.Dec23ThresholdClockQuantile
import KiwiLean.R404.Dec23ClockDiskCore
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! An integer-mesh single-snapshot clock calibration from one strictly
submedian LEFT-RIGHT crossing value. No other-clock CDF, shape comparison,
prior clock ratio, or size exponent convergence is required. -/
noncomputable section
namespace KiwiLean.R404.ThresholdClock
open Set Filter Real
open scoped ENNReal Topology
def step (a:ℕ→ℝ) (n:ℕ):ℝ:=1/(((n+1:ℕ):ℝ)^2*a (n+1))
theorem sharp_step {a:ℕ→ℝ}{d:ℝ}(dp:0<d)
    (sharp:Tendsto (fun n:ℕ=>a n*(n:ℝ)^(5/4:ℝ)) atTop (𝓝 d)):
    Tendsto (fun n=>step a n*((n+1:ℕ):ℝ)^(3/4:ℝ)) atTop (𝓝 d⁻¹) ∧ ∀ᶠ n in atTop,0<step a n:=by
  have H:=sharp.comp (tendsto_add_atTop_nat 1)
  have pos:∀ᶠ n:ℕ in atTop,0<a (n+1):=(H.eventually (eventually_gt_nhds dp)).mono
    (fun n h=>pos_of_mul_pos_left h (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  constructor
  · apply (H.inv₀ dp.ne').congr'
    filter_upwards [pos] with n ap
    let m:ℝ:=(n+1:ℕ)
    have mp:0<m:=by dsimp only [m];exact_mod_cast Nat.zero_lt_succ n
    have power:m^(5/4:ℝ)*m^(3/4:ℝ)=m^2:=by rw [←Real.rpow_add mp];norm_num
    change (a (n+1)*m^(5/4:ℝ))⁻¹=1/(m^2*a (n+1))*m^(3/4:ℝ)
    rw [←power]
    field_simp [ap.ne',(Real.rpow_pos_of_pos mp (5/4:ℝ)).ne',(Real.rpow_pos_of_pos mp (3/4:ℝ)).ne']
  · filter_upwards [pos] with n hp
    unfold step
    positivity

theorem single_negative_quantile (P:ℕ→ℝ→ℝ) (mono:∀n,Monotone (P n)){a:ℕ→ℝ}{d:ℝ}(dp:0<d)
    (sharp:Tendsto (fun n:ℕ=>a n*(n:ℝ)^(5/4:ℝ)) atTop (𝓝 d))
    (F:ℝ→ℝ) (strict:StrictMono F) (cont:Continuous F) (tail:Tendsto F atBot (𝓝 0))
    (cdf:∀t,Tendsto (fun n=>P n (t*step a n)) atTop (𝓝 (F t)))
    (bias:ℕ→ℝ){b:ℝ}(bp:0<b) (small:b<F 0) (anchor:Tendsto (fun n=>P n (bias n)) atTop (𝓝 b)):
    ∃A:ℝ,0<A ∧ Tendsto (fun n=>bias n*((n+1:ℕ):ℝ)^(3/4:ℝ)) atTop (𝓝 (-A)):=by
  obtain ⟨z,neg,low⟩:=((eventually_lt_atBot (0:ℝ)).and (tail.eventually (eventually_lt_nhds bp))).exists
  obtain ⟨x,_,eq⟩:=intermediate_value_Icc neg.le cont.continuousOn ⟨low.le,small.le⟩
  have xn:x<0:=strict.lt_iff_lt.mp (eq ▸ small)
  obtain ⟨clock,pos⟩:=sharp_step dp sharp
  have ratio:=ratio_from_quantile P mono bias (step a) pos F strict x cdf (eq.symm ▸ anchor)
  refine ⟨-(x*d⁻¹),neg_pos.mpr (mul_neg_of_neg_of_pos xn (inv_pos.mpr dp)),?_⟩
  rw [neg_neg]
  apply (ratio.mul clock).congr'
  filter_upwards [pos] with n h
  field_simp [h.ne']
#print axioms sharp_step
#print axioms single_negative_quantile
end KiwiLean.R404.ThresholdClock
import KiwiLean.R398.GridProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LiminfLimsup

/-! The quantitative polygon estimate is the sole analytic input to
the diameter transfer. The coefficient is a function of the exact
polygon; it does not depend on the grid denominator or on the scale. -/

namespace KiwiLean.R398

open Set Filter MeasureTheory Real
open KiwiLean.R404.Triangular
open scoped Topology
noncomputable section

def scaledDiameter (μ : Measure Config) (r : ℝ) : ℝ :=
  r ^ oneArmExponent * μ.real (diameterEvent r)

structure PolygonAsymptotic (μ : Measure Config) where
  coefficient : ∀ n : ℕ, (Dir n → ℝ) → ℝ
  eta : ℝ
  eta_pos : 0 < eta
  error : ℝ
  error_nonneg : 0 ≤ error
  scale : ℝ
  scale_ge_one : 1 ≤ scale
  square_pos : 0 < coefficient 2 (fun _ => 1)
  estimate : ∀ {n J : ℕ}, 2 ≤ n → 0 < J → ∀ {r : ℝ}, (J:ℝ)*scale ≤ r →
    ∀ {t : Dir n → ℝ}, (∀ i, 1/(J:ℝ) ≤ t i ∧ t i ≤ 1) →
    |r ^ oneArmExponent * μ.real (polygonHit n (fun i => r*t i)) - coefficient n t| ≤
      error * (J:ℝ)^(oneArmExponent+eta) * r^(-eta)

namespace PolygonAsymptotic

variable {μ : Measure Config} [IsProbabilityMeasure μ] (A : PolygonAsymptotic μ)

def gridError (n J : ℕ) (r : ℝ) : ℝ :=
  (1 + (2*(J:ℝ))^(2*n)) * (A.error * (J:ℝ)^(oneArmExponent+A.eta) * r^(-A.eta))

theorem grid_bound {n J : ℕ} (hn : 2 ≤ n) (hJ : 0 < J) {r : ℝ}
    (hr : (J:ℝ)*A.scale ≤ r) :
    |r^oneArmExponent * μ.real (gridEvent n J r) - gridCoefficient J (A.coefficient n)| ≤
      A.gridError n J r := by
  have hpos : 0 < r :=
    (mul_pos (by positivity) (lt_of_lt_of_le (by norm_num) A.scale_ge_one)).trans_le hr
  rw [measureReal_gridEvent μ hJ hpos.le,gridCoefficient,gridError]
  refine gridLinear_error hJ (by have := A.error_nonneg; positivity) (fun q hp hq => ?_)
  apply A.estimate hn hJ hr
  intro i
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hp i) (by positivity),
    (div_le_one (by positivity)).2 (by exact_mod_cast hq i)⟩

omit [IsProbabilityMeasure μ] in
theorem gridError_tendsto (n J : ℕ) :
    Tendsto (A.gridError n J) atTop (𝓝 0) := by
  unfold gridError
  simp_rw [← mul_assoc]
  simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop A.eta_pos)

theorem grid_tendsto {n J : ℕ} (hn : 2 ≤ n) (hJ : 0 < J) :
    Tendsto (fun r : ℝ => r^oneArmExponent * μ.real (gridEvent n J r)) atTop
      (𝓝 (gridCoefficient J (A.coefficient n))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    _ (A.gridError_tendsto n J)
  filter_upwards [eventually_ge_atTop ((J:ℝ)*A.scale)] with r hr
  simpa only [Real.dist_eq] using A.grid_bound hn hJ hr

omit [IsProbabilityMeasure μ] in
theorem square_tendsto :
    Tendsto (fun r : ℝ => r^oneArmExponent * μ.real (polygonHit 2 (fun _ => r))) atTop
      (𝓝 (A.coefficient 2 (fun _ => 1))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have he : Tendsto (fun r : ℝ => A.error*r^(-A.eta)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop A.eta_pos)
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ he
  filter_upwards [eventually_ge_atTop A.scale] with r hr
  have hb := A.estimate (n := 2) (J := 1) (by norm_num) (by norm_num)
    (r := r) (by simpa only [Nat.cast_one,one_mul] using hr)
    (t := fun _ => 1) (by simp)
  simpa only [dist_eq,Nat.cast_one,mul_one,one_rpow] using hb

include A in
theorem eventually_comparable :
    ∃ l u : ℝ, 0 < l ∧ ∀ᶠ r : ℝ in atTop, l ≤ scaledDiameter μ r ∧ scaledDiameter μ r ≤ u := by
  let c := A.coefficient 2 (fun _ => 1)
  let f := fun r : ℝ => r^oneArmExponent * μ.real (polygonHit 2 (fun _ => r))
  have hc : 0 < c := A.square_pos
  have hf : Tendsto f atTop (𝓝 c) := A.square_tendsto
  have hf' : Tendsto (fun r : ℝ => f (r/4)) atTop (𝓝 c) :=
    hf.comp (tendsto_id.atTop_div_const (by norm_num))
  refine ⟨c/2,4^oneArmExponent*(2*c),by positivity,?_⟩
  filter_upwards [hf.eventually (eventually_gt_nhds (by linarith : c/2 < c)),
    hf'.eventually (eventually_lt_nhds (by linarith : c < 2*c)),
    eventually_ge_atTop (0:ℝ)] with r hlow hu hr
  constructor
  · exact hlow.le.trans (mul_le_mul_of_nonneg_left
      (measureReal_mono (polygonHit_subset_diameterEvent 2 r)) (Real.rpow_nonneg hr _))
  · have hs : diameterEvent r ⊆ polygonHit 2 (fun _ => r/4) := by
      apply Subset.trans _ (diameterEvent_subset_polygonHit (n := 2) le_rfl (r/4))
      rintro ω ⟨x,hx,y,hy,hd⟩
      refine ⟨x,hx,y,hy,?_⟩
      have hh := shrink_ge_half (n := 2) le_rfl
      have hcap : 2/shrink 2 ≤ (4:ℝ) := (div_le_iff₀ (by linarith)).2 (by linarith)
      calc
        _ ≤ 4*(r/4) := mul_le_mul_of_nonneg_right hcap (by positivity)
        _ < _ := by linarith
    have he : r^oneArmExponent = (4:ℝ)^oneArmExponent * (r/4)^oneArmExponent := by
      rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity),show 4*(r/4)=r by ring]
    calc
      _ ≤ r^oneArmExponent * μ.real (polygonHit 2 (fun _ => r/4)) :=
        mul_le_mul_of_nonneg_left (measureReal_mono hs) (Real.rpow_nonneg hr _)
      _ = 4^oneArmExponent*f (r/4) := by rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu.le (by positivity)

end PolygonAsymptotic

end
end KiwiLean.R398

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! K1613, §5. Uniform exponential radius tails yield a uniform
strictly smaller exponential moment. Only the integer tail bounds
are needed, by integrating a countable majorant. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem exponential_tail_moment {E : Type*} [MeasurableSpace E]
    (μ : Measure E) {X : E→ℝ} (hX : Measurable X) (nonneg : ∀ᵐ x ∂μ, 0≤X x)
    {C c : ℝ} (hC : 0≤C) (hc : 0<c)
    (tail : ∀ k : ℕ, μ {x | (k:ℝ)≤X x} ≤ ENNReal.ofReal (C*Real.exp (-c*k))) :
    (∫⁻ x, ENNReal.ofReal (Real.exp ((c/2)*X x)) ∂μ) ≤
      ENNReal.ofReal (C*Real.exp (c/2)/(1-Real.exp (-c/2))) := by
  let b := c/2
  have hb : 0<b := by dsimp [b]; positivity
  let A (k : ℕ) := {x : E | (k:ℝ)≤X x}
  have mA (k : ℕ) : MeasurableSet (A k) := measurableSet_le measurable_const hX
  let g (k : ℕ) : E→ℝ≥0∞ := (A k).indicator (fun _ => ENNReal.ofReal (Real.exp (b*(k+1))))
  have gm (k : ℕ) : Measurable (g k) := measurable_const.indicator (mA k)
  have point : ∀ᵐ x ∂μ, ENNReal.ofReal (Real.exp (b*X x))≤∑' k, g k x := by
    filter_upwards [nonneg] with x hx
    let k := ⌊X x⌋₊
    have lo : (k:ℝ)≤X x := Nat.floor_le hx
    have hi : X x<(k:ℝ)+1 := Nat.lt_floor_add_one (X x)
    calc
      _ ≤ ENNReal.ofReal (Real.exp (b*((k:ℝ)+1))) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi.le hb.le))
      _ = g k x := by
        dsimp [g]
        rw [indicator_of_mem (show x∈A k from lo)]
      _ ≤ _ := ENNReal.le_tsum (f := fun k => g k x) k
  have hg (k : ℕ) : (∫⁻ x, g k x ∂μ)≤ENNReal.ofReal (C*Real.exp b*(Real.exp (-b))^k) := by
    change (∫⁻ x, (A k).indicator (fun _ => ENNReal.ofReal (Real.exp (b*((k:ℝ)+1)))) x ∂μ)≤_
    rw [lintegral_indicator (mA k),lintegral_const, Measure.restrict_apply_univ]
    have h : ENNReal.ofReal (Real.exp (b*((k:ℝ)+1)))*μ (A k) ≤
        ENNReal.ofReal (Real.exp (b*((k:ℝ)+1)))*ENNReal.ofReal (C*Real.exp (-c*k)) := by
      gcongr
      exact tail k
    refine h.trans_eq ?_
    rw [←ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    calc
      _ = C*Real.exp (b*((k:ℝ)+1)+(-c*k)) := by rw [Real.exp_add]; ring
      _ = C*Real.exp (b+(k:ℝ)*(-b)) := by congr 2; dsimp [b]; ring
      _ = _ := by rw [Real.exp_add,Real.exp_nat_mul,mul_assoc]

  calc
    _ ≤ ∫⁻ x, ∑' k, g k x ∂μ := lintegral_mono_ae point
    _ = ∑' k, ∫⁻ x, g k x ∂μ := lintegral_tsum (fun k => (gm k).aemeasurable)
    _ ≤ ∑' k, ENNReal.ofReal (C*Real.exp b*(Real.exp (-b))^k) := ENNReal.tsum_le_tsum hg
    _ = _ := by
      have he : Real.exp (-b)<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
      rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_geometric_of_lt_one (Real.exp_nonneg _) he).mul_left (C*Real.exp b)),
        tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) he,div_eq_mul_inv]
      simp only [b, neg_div]

#print axioms exponential_tail_moment
end KiwiLean.R404.Shape
end

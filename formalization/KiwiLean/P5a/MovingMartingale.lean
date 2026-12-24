module

public import KiwiLean.P5a.BernsteinClock
public import KiwiLean.P5a.Interpolate
public import KiwiLean.P5a.UpperReduction
import Mathlib.MeasureTheory.Function.Floor

/-!
# Predictable comparisons of interpolated targets

A predictable coefficient may suppress selected times. The jump bound uses
the weighted separation, while the exact conditional variance retains the
square of the coefficient and uses the common law of the walk increments.
-/

@[expose] public section
namespace KiwiLean.P5a
open Filter MeasureTheory ProbabilityTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

theorem measurable_interpolatedNoise [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : Integrable Y μ) {α : Type*} {m : MeasurableSpace α} {S A Z : α → ℝ}
    (hS : Measurable[m] S) (hA : Measurable[m] A) (hZ : Measurable[m] Z) :
    Measurable[m] (fun p => interpolatedNoise μ Y (S p) (A p) (Z p)) := by
  have hN : Continuous (fun q : ℝ × ℝ => clockNoise μ Y q.1 q.2) :=
    ((lipschitzWith_clock hY).continuous.comp continuous_fst).sub
      ((continuous_fst.add continuous_snd).abs.sub continuous_fst.abs)
  have hn {i : α → ℤ} (hi : Measurable[m] i) :
      Measurable[m] (fun p => clockNoise μ Y (S p - i p) (Z p)) :=
    hN.measurable.comp ((hS.sub ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hi)).prodMk hZ)
  have hr := hA.sub ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hA.floor)
  exact ((measurable_const.sub hr).mul (hn hA.floor)).add
    (hr.mul (hn (hA.floor.add measurable_const)))

/-- Freeze the two targets and position before step t. The last argument is
the increment, so the same function can be evaluated or integrated. -/
noncomputable def movingDifference (μ : Measure Ω) (X A B : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) (y : ℝ) : ℝ :=
  interpolatedNoise μ (X 0) (walk (sample X ω) t) (A t ω) y -
    interpolatedNoise μ (X 0) (walk (sample X ω) t) (B t ω) y

variable {A B W : ℕ → Ω → ℝ} {n : ℕ} {b : ℝ}

theorem ClockLaw.moving_weight (h : ClockLaw X μ)
    (hA : ∀ t < n, Measurable[walkPast h.meas t] (A t))
    (hB : ∀ t < n, Measurable[walkPast h.meas t] (B t))
    (hW : ∀ t < n, Measurable[walkPast h.meas t] (W t))
    (hwidth : ∀ t < n, ∀ ω, |W t ω| * |A t ω - B t ω| ≤ b) :
    let D := fun t ω => W t ω * movingDifference μ X A B t ω (X t ω)
    BoundedDifferences μ (walkPast h.meas) D n (4 * b) ∧
    ∀ᵐ ω ∂μ, predictableVariance μ (walkPast h.meas) D n ω =
      ∑ t ∈ range n, W t ω ^ 2 * ∫ x, movingDifference μ X A B t ω (X 0 x) ^ 2 ∂μ := by
  intro D
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hi := h.square.integrable (by norm_num)
  let f := fun t (p : Ω × ℝ) => W t p.1 * movingDifference μ X A B t p.1 p.2
  have hm : ∀ t < n, Measurable[(walkPast h.meas t).prod inferInstance] (f t) := by
    intro t ht
    have hs := measurable_position h.meas t
    exact ((hW t ht).comp measurable_fst).mul
      ((measurable_interpolatedNoise hi (hs.comp measurable_fst)
        ((hA t ht).comp measurable_fst) measurable_snd).sub
      (measurable_interpolatedNoise hi (hs.comp measurable_fst)
        ((hB t ht).comp measurable_fst) measurable_snd))
  have hsize : ∀ t < n, ∀ ω y, |f t (ω,y)| ≤ 4 * b := by
    intro t ht ω y
    dsimp only [f, movingDifference]
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (abs_interpolatedNoise_sub_le hi _ _ _ _)
      (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hwidth t ht ω) (by norm_num)
  have hcenter : ∀ t < n, ∀ ω, (∫ x, f t (ω, X t x) ∂μ) = 0 := by
    intro t ht ω
    have hme : Measurable (fun y => f t (ω, y)) := (hm t ht).comp measurable_prodMk_left
    have he : (∫ x, f t (ω, X t x) ∂μ) = ∫ x, f t (ω, X 0 x) ∂μ :=
      ((h.law t 0).comp hme).integral_eq
    rw [he]
    dsimp only [f, movingDifference]
    have hi' (a : ℝ) := (memLp_interpolatedNoise h.square
      (walk (sample X ω) t) a).integrable (by norm_num)
    rw [integral_const_mul, integral_sub (hi' _) (hi' _),
      integral_interpolatedNoise h.square, integral_interpolatedNoise h.square, sub_self, mul_zero]
  obtain ⟨hD,hV⟩ := boundedDifferences_fresh
    (fun t _ => measurable_walkPast h.meas (Nat.lt_succ_self t))
    (fun t _ => walkPast_indep h.meas h.indep t) f hm hsize hcenter
  refine ⟨hD, ?_⟩
  filter_upwards [hV] with ω hω
  refine hω.trans (sum_congr rfl fun t ht => ?_)
  have hme : Measurable (fun y => f t (ω, y)) :=
    (hm t (mem_range.mp ht)).comp measurable_prodMk_left
  have he : (∫ x, f t (ω, X t x) ^ 2 ∂μ) = ∫ x, f t (ω, X 0 x) ^ 2 ∂μ :=
    ((h.law t 0).comp (hme.pow_const 2)).integral_eq
  rw [he]
  simp only [f, mul_pow, integral_const_mul]

theorem ClockLaw.moving_weight_of_le_one (h : ClockLaw X μ)
    (hA : ∀ t < n, Measurable[walkPast h.meas t] (A t))
    (hB : ∀ t < n, Measurable[walkPast h.meas t] (B t))
    (hW : ∀ t < n, Measurable[walkPast h.meas t] (W t))
    (hw : ∀ t < n, ∀ ω, |W t ω| ≤ 1)
    (hab : ∀ t < n, ∀ ω, |A t ω - B t ω| ≤ b) :
    let D := fun t ω => W t ω * movingDifference μ X A B t ω (X t ω)
    BoundedDifferences μ (walkPast h.meas) D n (4 * b) ∧
    ∀ᵐ ω ∂μ, predictableVariance μ (walkPast h.meas) D n ω =
      ∑ t ∈ range n, W t ω ^ 2 * ∫ x, movingDifference μ X A B t ω (X 0 x) ^ 2 ∂μ := by
  apply h.moving_weight hA hB hW
  exact fun t ht ω => (mul_le_of_le_one_left (abs_nonneg _) (hw t ht ω)).trans (hab t ht ω)

theorem ClockLaw.moving (h : ClockLaw X μ)
    (hA : ∀ t < n, Measurable[walkPast h.meas t] (A t))
    (hB : ∀ t < n, Measurable[walkPast h.meas t] (B t))
    (hab : ∀ t < n, ∀ ω, |A t ω - B t ω| ≤ b) :
    let D := fun t ω => movingDifference μ X A B t ω (X t ω)
    BoundedDifferences μ (walkPast h.meas) D n (4 * b) ∧
    ∀ᵐ ω ∂μ, predictableVariance μ (walkPast h.meas) D n ω =
      ∑ t ∈ range n, ∫ x, movingDifference μ X A B t ω (X 0 x) ^ 2 ∂μ := by
  simpa only [one_mul, one_pow] using h.moving_weight hA hB
    (W := fun _ _ => 1) (fun _ _ => measurable_const) (b := b) (by simpa only [abs_one, one_mul])

end KiwiLean.P5a

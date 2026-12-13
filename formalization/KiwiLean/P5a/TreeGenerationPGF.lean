module

public import KiwiLean.P5a.Offspring
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Probability generating functions for discrete laws

The nonnegative expectation commutes with PMF operations even on infinite
types. To recover the coefficients, compare two generating functions at
small positive arguments and bound the remaining tail by the next power.
-/

@[expose] public section

namespace KiwiLean.P5a.Forest

open MeasureTheory
open scoped ENNReal

private theorem coefficient_le {p q : ℕ → ℝ} {F : ℝ → ℝ} {l : ℕ}
    (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n) (hqsum : HasSum q 1)
    (h₁ : ∀ z : ℝ, 0 < z → z ≤ 1 → HasSum (fun n => p n * z^n) (F z))
    (h₂ : ∀ z : ℝ, 0 < z → z ≤ 1 → HasSum (fun n => q n * z^n) (F z))
    (hprev : ∀ n < l, p n = q n) : p l ≤ q l := by
  by_contra! hlt
  let z := min 1 ((p l - q l) / 2)
  have hz : 0 < z := lt_min zero_lt_one (by linarith)
  have hz' : z ≤ 1 := min_le_left _ _
  have htail := (h₁ z hz hz').add (hqsum.mul_right (z^(l+1)))
  have hdiff := (h₂ z hz hz').add (hasSum_ite_eq l ((p l - q l) * z^l))
  have h : F z + (p l - q l) * z^l ≤ F z + 1 * z^(l+1) := by
    refine hasSum_le (fun n => ?_) hdiff htail
    rcases lt_trichotomy n l with hn | rfl | hn
    · rw [ite_eq_right hn.ne, hprev n hn, add_zero]
      exact le_add_of_nonneg_right (mul_nonneg (hq n) (by positivity))
    · rw [ite_eq_left rfl]
      linarith only [mul_nonneg (hq n) (show 0 ≤ z^(n+1) by positivity)]
    · rw [ite_eq_right hn.ne', add_zero]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz.le hz' hn) (hq n)).trans
        (le_add_of_nonneg_left (mul_nonneg (hp n) (by positivity)))
  have hle : p l - q l ≤ z := by
    apply le_of_mul_le_mul_right _ (show 0 < z^l by positivity)
    rw [pow_succ] at h
    linarith
  linarith [show z ≤ (p l - q l) / 2 from min_le_right _ _]

/-- Generating functions on `(0,1]` determine all probability masses. -/
theorem pgf_unique {p q : ℕ → ℝ} {F : ℝ → ℝ}
    (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n) (hpsum : HasSum p 1) (hqsum : HasSum q 1)
    (h₁ : ∀ z : ℝ, 0 < z → z ≤ 1 → HasSum (fun n => p n * z^n) (F z))
    (h₂ : ∀ z : ℝ, 0 < z → z ≤ 1 → HasSum (fun n => q n * z^n) (F z)) :
    ∀ l, p l = q l := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    exact le_antisymm (coefficient_le hp hq hqsum h₁ h₂ ih)
      (coefficient_le hq hp hpsum h₂ h₁ (fun n hn => (ih n hn).symm))

variable {α β : Type*}

/-- Nonnegative expectation with respect to a PMF. -/
noncomputable def massSum (p : PMF α) (f : α → ℝ≥0∞) := ∑' x, p x * f x

theorem massSum_pure (x : α) (f : α → ℝ≥0∞) : massSum (PMF.pure x) f = f x := by
  classical
  simp [massSum, PMF.pure_apply]

theorem massSum_bind (p : PMF α) (q : α → PMF β) (f : β → ℝ≥0∞) :
    massSum (p.bind q) f = massSum p (fun x => massSum (q x) f) := by
  simp only [massSum, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left,
    mul_assoc]
  exact ENNReal.tsum_comm

theorem massSum_map (p : PMF α) (q : α → β) (f : β → ℝ≥0∞) :
    massSum (p.map q) f = massSum p (fun x => f (q x)) := by
  rw [PMF.map, massSum_bind]
  simp only [Function.comp_apply, massSum_pure]

theorem massSum_mul_left (p : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    massSum p (fun x => c * f x) = c * massSum p f := by
  simp only [massSum, mul_left_comm (p _) c, ENNReal.tsum_mul_left]

theorem massSum_mul_right (p : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    massSum p (fun x => f x * c) = massSum p f * c := by
  simp only [massSum, ← mul_assoc, ENNReal.tsum_mul_right]

/-- Pass a convergent series of nonnegative terms to the extended-real
expectation of powers. -/
theorem massSum_of_hasSum (p : PMF ℕ) {f : ℕ → ℝ} (hp : ∀ n, p n = ENNReal.ofReal (f n))
    (hf : ∀ n, 0 ≤ f n) {z s : ℝ} (hz : 0 ≤ z)
    (hs : HasSum (fun n => f n * z^n) s) :
    massSum p (fun n => (ENNReal.ofReal z)^n) = ENNReal.ofReal s := by
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (hf n) (pow_nonneg hz n)) hs.summable]
  exact tsum_congr fun n => by rw [hp n, ENNReal.ofReal_mul (hf n), ENNReal.ofReal_pow hz]

theorem hasSum_of_massSum (p : PMF ℕ) {z s : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hs : 0 ≤ s) (he : massSum p (fun n => (ENNReal.ofReal z)^n) = ENNReal.ofReal s) :
    HasSum (fun n => (p n).toReal * z^n) s := by
  have h₁ : Summable (fun n => (p n).toReal) :=
    ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
  have h₂ : Summable (fun n => (p n).toReal * z^n) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hz hz')) h₁
  have h₃ := massSum_of_hasSum p (fun n => (ENNReal.ofReal_toReal (p.apply_ne_top n)).symm)
    (fun _ => ENNReal.toReal_nonneg) hz h₂.hasSum
  have h₄ := congrArg ENNReal.toReal (h₃.symm.trans he)
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun _ => by positivity), ENNReal.toReal_ofReal hs] at h₄
  exact h₂.hasSum_iff.mpr h₄

/-- Identify any nonnegative integer-valued statistic via the generating
function of the explicit generation law. -/
theorem generation_of_massSum [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (f : α → ℕ) (a : ℕ)
    (he : ∀ z : ℝ, 0 < z → z ≤ 1 →
      massSum p (fun x => (ENNReal.ofReal z)^(f x)) = ENNReal.ofReal (generationPGF a z)) (l : ℕ) :
    p.toMeasure.real {x | f x = l} = generationMass a l := by
  let q := p.map f
  have hq : ∀ z : ℝ, 0 < z → z ≤ 1 →
      HasSum (fun n => (q n).toReal * z^n) (generationPGF a z) := by
    intro z hz hz'
    have hden : 0 < 1 + a * (1 - z) := by
      have : 0 ≤ 1 - z := sub_nonneg.mpr hz'
      positivity
    have hs := hasSum_generationPGF a z hz.le hden
    have hpos : 0 ≤ generationPGF a z := hs.nonneg fun n =>
      mul_nonneg (generationMass_nonneg a n) (pow_nonneg hz.le _)
    apply hasSum_of_massSum q hz.le hz' hpos
    rw [show q = p.map f from rfl, massSum_map, he z hz hz']
  have hsum : HasSum (fun n => (q n).toReal) 1 := by
    simpa [generationPGF] using hq 1 one_pos le_rfl
  have hcoef : (q l).toReal = generationMass a l := by
    refine pgf_unique (fun _ => ENNReal.toReal_nonneg) (generationMass_nonneg a)
      hsum (hasSum_generationMass a) hq (fun z hz hz' => hasSum_generationPGF a z hz.le ?_) l
    have : 0 ≤ 1 - z := sub_nonneg.mpr hz'
    positivity
  rw [measureReal_def, PMF.toMeasure_apply_eq_tsum, ← hcoef]
  congr 1
  rw [show q = p.map f from rfl, PMF.map_apply]
  exact tsum_congr fun x => by simp [Set.indicator, eq_comm]

end KiwiLean.P5a.Forest

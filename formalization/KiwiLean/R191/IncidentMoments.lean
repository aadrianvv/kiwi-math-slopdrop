module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! R191 (6): from the common-cap operator bound to the two incidence
moments. The bilinear operator estimate is a hypothesis; this file does
not supply the geometric comparison or Plancherel step. -/

open MeasureTheory Set

namespace KiwiLean.R191.IncidentMoments

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

noncomputable def squareNorm (f : X → ℝ) : ℝ :=
  Real.sqrt (∫ x, f x ^ 2 ∂μ)

noncomputable def degree (R : X × X → ℝ) (x : X) : ℝ :=
  ∫ y, R (x, y) ∂μ

def BilinearBound (R : X × X → ℝ) (A : ℝ) : Prop :=
  ∀ f g : X → ℝ, MemLp f 2 μ → MemLp g 2 μ →
    (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
    (∫ x, f x * (∫ y, R (x, y) * g y ∂μ) ∂μ) ≤
      A * squareNorm μ f * squareNorm μ g

private theorem from_square_test {A W S : ℝ} (hW : 0 ≤ W) (hS : 0 ≤ S)
    (test : S ≤ A * Real.sqrt S * Real.sqrt W) : S ≤ A ^ 2 * W := by
  by_cases z : S = 0
  · rw [z]
    positivity
  have pos : 0 < Real.sqrt S := Real.sqrt_pos.2 (lt_of_le_of_ne hS (Ne.symm z))
  have bound : Real.sqrt S ≤ A * Real.sqrt W := by
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [Real.mul_self_sqrt hS]
    convert test using 1
    ring
  have sq : (Real.sqrt S) ^ 2 ≤ (A * Real.sqrt W) ^ 2 := by
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) bound _
  rwa [Real.sq_sqrt hS, mul_pow, Real.sq_sqrt hW] at sq

theorem incident_moments [IsFiniteMeasure μ]
    {W : Set X} (wet : MeasurableSet W) {R : X × X → ℝ} (measR : Measurable R)
    (bounds : ∀ z, R z ∈ Icc (0 : ℝ) 1)
    (supported : ∀ x y, R (x,y) ≠ 0 → x ∈ W ∧ y ∈ W)
    {A : ℝ} (op : BilinearBound μ R A) :
    (∫ x, degree μ R x ^ 2 ∂μ) ≤ A ^ 2 * μ.real W ∧
    (∫ x, degree μ R x ∂μ) ≤ A * μ.real W := by
  classical
  let I : X → ℝ := W.indicator 1
  let V : X → ℝ := degree μ R
  have imeas : Measurable I := measurable_const.indicator wet
  have ibounds (x : X) : I x ∈ Icc (0 : ℝ) 1 := by
    by_cases h : x ∈ W <;> simp [I, h]
  have iLp : MemLp I 2 μ :=
    memLp_of_bounded (Filter.Eventually.of_forall ibounds) imeas.aestronglyMeasurable 2
  have isq (x : X) : I x ^ 2 = I x := by
    by_cases h : x ∈ W <;> simp [I, h]
  have iMass : (∫ x, I x ^ 2 ∂μ) = μ.real W := by
    simp_rw [isq]
    exact integral_indicator_one wet
  have vmeas : AEStronglyMeasurable V μ := measR.aestronglyMeasurable.integral_prod_right'
  have vbounds (x : X) : V x ∈ Icc (0 : ℝ) (μ.real Set.univ) := by
    change 0 ≤ (∫ y, R (x,y) ∂μ) ∧ (∫ y, R (x,y) ∂μ) ≤ μ.real Set.univ
    have my : Measurable (fun y => R (x,y)) :=
      measR.comp (measurable_const.prodMk measurable_id)
    have inty : Integrable (fun y => R (x,y)) μ :=
      (integrable_const (1 : ℝ)).mono' my.aestronglyMeasurable <|
        Filter.Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (bounds (x,y)).1]
          exact (bounds (x,y)).2
    refine ⟨integral_nonneg (fun y => (bounds (x,y)).1), ?_⟩
    calc
      (∫ y, R (x,y) ∂μ) ≤ ∫ _y : X, (1 : ℝ) ∂μ :=
        integral_mono inty (integrable_const _) (fun y => (bounds (x,y)).2)
      _ = μ.real Set.univ := by simp
  have vLp : MemLp V 2 μ :=
    memLp_of_bounded (Filter.Eventually.of_forall vbounds) vmeas 2
  have rv (x : X) : (∫ y, R (x,y) * I y ∂μ) = V x := by
    apply integral_congr_ae
    filter_upwards with y
    by_cases h : R (x,y) = 0
    · simp [h]
    · simp [I, (supported x y h).2]
  have iv (x : X) : I x * V x = V x := by
    by_cases h : x ∈ W
    · simp [I, h]
    · have zero (y : X) : R (x,y) = 0 := by
        by_contra hn
        exact h (supported x y hn).1
      simp [I, h, V, degree, zero]
  have sqtest := op V I vLp iLp (fun x => (vbounds x).1) (fun x => (ibounds x).1)
  simp_rw [rv, ← pow_two] at sqtest
  unfold squareNorm at sqtest
  rw [iMass] at sqtest
  have mtest := op I I iLp iLp (fun x => (ibounds x).1) (fun x => (ibounds x).1)
  simp_rw [rv, iv] at mtest
  unfold squareNorm at mtest
  rw [iMass, mul_assoc, Real.mul_self_sqrt measureReal_nonneg] at mtest
  exact ⟨from_square_test measureReal_nonneg (integral_nonneg (fun _ => sq_nonneg _)) sqtest,
    mtest⟩

#print axioms incident_moments

end KiwiLean.R191.IncidentMoments

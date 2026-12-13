import KiwiLean.P5a.DualDiscount

/-! Two ordinary forward sample blocks. In a restricted block we
require that every partial sum, measured relative to that block's
own origin, have modulus less than L. This operator still commutes
with unconstrained convolution; no reversal of paths is needed. -/
namespace KiwiLean.P5a.Crossing.Dual.Local
open MeasureTheory
noncomputable section

def Test (f : ℝ → ℝ) : Prop := Measurable f ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1

def free (μ : Measure ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, z => f z
  | n+1, f, z => ∫ y, free μ n f (z+y) ∂μ

def tight (μ : Measure ℝ) (q : ℝ → ℝ) (L : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ → ℝ
  | 0, f, x, z => if |x| < L then f z else 0
  | n+1, f, x, z =>
    if |x| < L then ∫ y, q y * tight μ q L n f (x+y) (z+y) ∂μ else 0

def safe (μ : Measure ℝ) (q : ℝ → ℝ) (L : ℝ) (n : ℕ) (f : ℝ → ℝ) :=
  tight μ q L n f 0

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {q f : ℝ → ℝ} {L : ℝ}

theorem Test.shift (hf : Test f) (z : ℝ) : Test (fun y ↦ f (z+y)) :=
  ⟨hf.1.comp (measurable_const.add measurable_id),fun _ ↦ hf.2 _⟩

theorem Test.mul (hq : Test q) (hf : Test f) : Test (fun y ↦ q y * f y) :=
  ⟨hq.1.mul hf.1,fun y ↦ ⟨mul_nonneg (hq.2 y).1 (hf.2 y).1,
    (mul_le_of_le_one_left (hf.2 y).1 (hq.2 y).2).trans (hf.2 y).2⟩⟩

theorem Test.int (hf : Test f) : Integrable f μ := bounded_test hf.1 hf.2

theorem Test.average (hf : Test f) :
    0 ≤ (∫ y, f y ∂μ) ∧ (∫ y, f y ∂μ) ≤ 1 :=
  ⟨integral_nonneg (fun _ ↦ (hf.2 _).1),
    (integral_mono hf.int (integrable_const 1) (fun y ↦ (hf.2 y).2)).trans_eq (by simp)⟩

theorem Test.steps (μ : Measure ℝ) [IsProbabilityMeasure μ] (hf : Test f) (n : ℕ) :
    Test (free μ n f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    have hm : Measurable (fun p : ℝ × ℝ ↦ free μ n f (p.1+p.2)) :=
      ih.1.comp (measurable_fst.add measurable_snd)
    exact ⟨hm.stronglyMeasurable.integral_prod_right'.measurable,fun z ↦ (ih.shift z).average⟩

theorem free_add (μ : Measure ℝ) (n k : ℕ) (f : ℝ → ℝ) :
    free μ (n+k) f = free μ k (free μ n f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext z
    change (∫ y, free μ (n+k) f (z+y) ∂μ) =
      ∫ y, free μ k (free μ n f) (z+y) ∂μ
    rw [ih]

theorem tight_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] (hq : Test q) (hf : Test f)
    (L : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ tight μ q L n f p.1 p.2) := by
  have he : MeasurableSet {p : ℝ × ℝ | |p.1| < L} :=
    measurableSet_lt (continuous_abs.comp continuous_fst).measurable measurable_const
  induction n with
  | zero => exact Measurable.ite he (hf.1.comp measurable_snd) measurable_const
  | succ n ih =>
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
        q p.2 * tight μ q L n f (p.1.1 + p.2) (p.1.2 + p.2)) :=
      (hq.1.comp measurable_snd).mul (ih.comp
        ((measurable_fst.fst.add measurable_snd).prodMk (measurable_fst.snd.add measurable_snd)))
    exact Measurable.ite he hm.stronglyMeasurable.integral_prod_right'.measurable measurable_const

theorem tight_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] (hq : Test q) (hf : Test f)
    (L : ℝ) (n : ℕ) (x z : ℝ) :
    0 ≤ tight μ q L n f x z ∧ tight μ q L n f x z ≤ free μ n f z := by
  induction n generalizing x z with
  | zero => rw [tight,free]; split <;> simp [(hf.2 z).1]
  | succ n ih =>
    rw [tight]
    split
    · have hstep := (hf.steps μ n).shift z
      have hm : Measurable (fun y ↦ q y * tight μ q L n f (x+y) (z+y)) :=
        hq.1.mul ((tight_meas μ hq hf L n).comp
          ((measurable_const.add measurable_id).prodMk (measurable_const.add measurable_id)))
      have hb (y : ℝ) : 0 ≤ q y * tight μ q L n f (x+y) (z+y) ∧
          q y * tight μ q L n f (x+y) (z+y) ≤ free μ n f (z+y) :=
        ⟨mul_nonneg (hq.2 y).1 (ih _ _).1,
          (mul_le_of_le_one_left (ih _ _).1 (hq.2 y).2).trans (ih _ _).2⟩
      exact ⟨integral_nonneg fun y ↦ (hb y).1,integral_mono
        (bounded_test hm fun y ↦ ⟨(hb y).1,(hb y).2.trans (hstep.2 y).2⟩)
        hstep.int (fun y ↦ (hb y).2)⟩
    · exact ⟨le_rfl,((hf.steps μ _).2 z).1⟩

theorem tight_test (μ : Measure ℝ) [IsProbabilityMeasure μ] (hq : Test q) (hf : Test f)
    (L : ℝ) (n : ℕ) (x : ℝ) : Test (tight μ q L n f x) := by
  refine ⟨(tight_meas μ hq hf L n).comp (measurable_const.prodMk measurable_id),?_⟩
  intro z
  have hb := tight_bounds μ hq hf L n x z
  exact ⟨hb.1,hb.2.trans ((hf.steps μ n).2 z).2⟩

theorem tight_next (μ : Measure ℝ) [IsProbabilityMeasure μ] (hq : Test q) (hf : Test f)
    (L : ℝ) (n : ℕ) (x z : ℝ) :
    Test (fun y ↦ tight μ q L n f (x+y) (z+y)) :=
  ⟨(tight_meas μ hq hf L n).comp
    ((measurable_const.add measurable_id).prodMk (measurable_const.add measurable_id)),
    fun _ ↦ (tight_test μ hq hf L n _).2 _⟩

theorem commute_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (hq : Test q) (hf : Test f)
    (L : ℝ) (n : ℕ) (x z : ℝ) :
    tight μ q L n (free μ 1 f) x z = ∫ y, tight μ q L n f x (z+y) ∂μ := by
  induction n generalizing x z with
  | zero =>
    by_cases h : |x| < L <;> simp [tight,h,free]
  | succ n ih =>
    by_cases h : |x| < L
    · simp only [tight,ite_eq_left h]
      let g (t y : ℝ) := q t * tight μ q L n f (x+t) (z+y+t)
      have hm : Measurable (Function.uncurry g) :=
        (hq.1.comp measurable_fst).mul ((tight_meas μ hq hf L n).comp
          ((measurable_const.add measurable_fst).prodMk
            ((measurable_const.add measurable_snd).add measurable_fst)))
      have hi : Integrable (Function.uncurry g) (μ.prod μ) := by
        refine (integrable_const 1).mono' hm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
        have hb := (hq.mul (tight_next μ hq hf L n x (z+p.2))).2 p.1
        exact (Real.norm_of_nonneg hb.1).le.trans hb.2
      refine Eq.trans ?_ (integral_integral_swap hi)
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      change q t * tight μ q L n (free μ 1 f) (x+t) (z+t) = ∫ y, g t y ∂μ
      rw [ih,← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [g,add_right_comm z t y])
    · simp [tight,h]

theorem commute (μ : Measure ℝ) [IsProbabilityMeasure μ] (hq : Test q) (hf : Test f)
    (L : ℝ) (n k : ℕ) :
    safe μ q L n (free μ k f) = free μ k (safe μ q L n f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [free_add μ k 1 f]
    funext z
    change tight μ q L n (free μ 1 (free μ k f)) 0 z =
      ∫ y, free μ k (safe μ q L n f) (z+y) ∂μ
    rw [← ih]
    exact commute_one μ hq (hf.steps μ k) L n 0 z

#print axioms commute
end
end KiwiLean.P5a.Crossing.Dual.Local

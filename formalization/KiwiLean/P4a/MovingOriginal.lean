import KiwiLean.P4a.MovingLaw

/-! Exact physical-time probabilities starting at time one. The integer
boundary is a sequence only: its harmless floor extension is sampled
solely at the integer points. The end time need not be an integer. -/
namespace KiwiLean.P4a.Moving
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4b
open scoped ENNReal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H T : ℝ} {X : ℝ → Ω → ℝ}

def continuousProb (F : FBM H) (b : ℝ → ℝ) (T : ℝ) : ℝ :=
  F.μ.real {ω | ∀ t ∈ Icc 1 T, F.B t ω ≤ b t}

def integerProb (F : FBM H) (b : ℕ → ℝ) (T : ℝ) : ℝ :=
  F.μ.real {ω | ∀ n : ℕ, 0 < n → (n : ℝ) ≤ T → F.B n ω ≤ b n}

def integerBoundary (b : ℕ → ℝ) (t : ℝ) := b ⌊t⌋₊

@[simp] theorem integerBoundary_natCast (b : ℕ → ℝ) (n : ℕ) :
    integerBoundary b n = b n := by simp [integerBoundary]

theorem continuous_tests (f b : ℝ → ℝ) (hT : 0 < T) :
    (∀ x ∈ Icc 1 T, f x ≤ b x) ↔
      ∀ t ∈ Icc 0 (log T), f (exp t) ≤ b (exp t) := by
  refine ⟨fun h t ht ↦ h _ ⟨one_le_exp_iff.mpr ht.1,
    (exp_le_exp.mpr ht.2).trans_eq (exp_log hT)⟩,fun h x hx ↦ ?_⟩
  have hx' := zero_lt_one.trans_le hx.1
  have he := h (log x) ⟨log_nonneg hx.1,Real.log_le_log hx' hx.2⟩
  rwa [exp_log hx'] at he

theorem integer_tests (f : ℝ → ℝ) (b : ℕ → ℝ) (hT : 0 < T) :
    (∀ n : ℕ, 0 < n → (n : ℝ) ≤ T → f n ≤ b n) ↔
      ∀ t ∈ logGrid 0 (log T), f (exp t) ≤ integerBoundary b (exp t) := by
  constructor
  · rintro h t ⟨ht,n,hn,rfl⟩
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [exp_log hn',integerBoundary_natCast]
    exact h n hn ((Real.log_le_log_iff hn' hT).mp (by simpa only [zero_add] using ht.2))
  intro h n hn hnT
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have he := h (log n) ⟨⟨log_nonneg hs,by rw [zero_add]; exact Real.log_le_log hn' hnT⟩,
    n,hn,rfl⟩
  rwa [exp_log hn',integerBoundary_natCast] at he

theorem continuous_law (F : FBM H)
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1)
    (he : ∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (b : ℝ → ℝ) (hT : 0 < T) :
    continuousProb F b T = P.real (actual X (Icc 0 (log T)) (barrier H b)) := by
  unfold continuousProb Measure.real
  rw [← actual_law F hJ h₀ h₁ he hc]
  exact congrArg (fun A ↦ (F.μ A).toReal)
    (Set.ext fun ω ↦ continuous_tests (fun t ↦ F.B t ω) b hT)

theorem integer_law (F : FBM H)
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1)
    (he : ∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (b : ℕ → ℝ) (hT : 0 < T) :
    integerProb F b T =
      P.real (actual X (logGrid 0 (log T)) (barrier H (integerBoundary b))) := by
  unfold integerProb Measure.real
  rw [← actual_law F hJ h₀ h₁ he hc]
  exact congrArg (fun A ↦ (F.μ A).toReal)
    (Set.ext fun ω ↦ integer_tests (fun t ↦ F.B t ω) b hT)

#print axioms continuous_law
#print axioms integer_law
end
end KiwiLean.P4a.Moving

import KiwiLean.P4b.QuarterContacts
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp

/-! Prepend one independent Brownian segment with sufficiently negative
endpoint velocity and area. The two lower tests use a negative linear
barrier; the upper test has a positive intercept and starts at time zero. -/
namespace KiwiLean.P4b.Quarter
open Real Set MeasureTheory
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def Prepends (B I : Ω → ℝ → ℝ) (μ : Measure Ω) (α : ℝ) : Prop :=
  ∀ r u T : ℝ, 0 < r → 0 ≤ u → u ≤ T → ∀ f : ℝ → ℝ, Continuous f →
    α * μ.real {ω | ∀ t ∈ Icc u T, I ω t ≤ f t} ≤
      μ.real {ω | B ω r ≤ -4*√r ∧ I ω r ≤ -4*r*√r ∧
        ∀ t ∈ Icc u T, forth (B ω) (I ω) r t ≤ f t}

def Windows (I : Ω → ℝ → ℝ) (μ : Measure Ω) (p : ℝ → ℝ) : Prop :=
  ∀ r T : ℝ, 0 < r → r ≤ T →
    μ.real {ω | ∀ t ∈ Icc r T, I ω t ≤ 0} = p (log (T/r))

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {B I : Ω → ℝ → ℝ}
    {N : ℕ} {M α : ℝ} {p : ℝ → ℝ}

theorem prepend_integer (ha : Prepends B I μ α) (hw : Windows I μ p) (hN : 2 ≤ N) :
    α * p (log (2*N)) ≤ μ.real {ω | integerTest N (I ω)} := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have he := hw 1 (2*N) zero_lt_one (by linarith)
  rw [div_one] at he
  rw [← he]
  refine (ha 1 1 (2*N) zero_lt_one zero_le_one (by linarith) (fun _ ↦ 0)
    continuous_const).trans (measureReal_mono ?_)
  intro ω hω j hj hj'
  obtain ⟨hb,hi,h⟩ := hω
  rw [sqrt_one] at hb hi
  by_cases hj₁ : j = 1
  · subst j
    rw [Nat.cast_one]
    linarith
  have hj₂ : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
  have hj₃ : (j:ℝ) ≤ 2*N := by exact_mod_cast hj'
  have ht := h (j-1) ⟨by linarith,by linarith⟩
  unfold forth at ht
  rw [show 1+((j:ℝ)-1)=j by ring] at ht
  linarith only [ht,hi,hj₂,mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ j-1 by linarith)]

theorem prepend_central (ha : Prepends B I μ α) (hw : Windows I μ p) (hN : 2 ≤ N) :
    α * p (log 5) ≤ μ.real {ω | centralTest N (I ω)} := by
  let r := (N:ℝ)/2
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hr : 0 < r := by unfold r; linarith
  have he := hw r (5*r) hr (by linarith)
  rw [mul_div_cancel_right₀ _ hr.ne'] at he
  rw [← he]
  refine (ha r r (5*r) hr hr.le (by linarith) (fun _ ↦ 0)
    continuous_const).trans (measureReal_mono ?_)
  intro ω hω t ht
  obtain ⟨hb,hi,h⟩ := hω
  have hn' : 2*r = N := by unfold r; ring
  have ht' := h (t-r) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  unfold forth at ht'
  rw [show r+(t-r) = t by ring] at ht'
  have hs : √N ≤ 2*√r := by
    have hu := Real.sqrt_le_sqrt (show (N:ℝ) ≤ 4*r by linarith)
    rw [Real.sqrt_mul (by norm_num)] at hu
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)] at hu
    exact hu
  linarith only [ht',hi,mul_le_mul_of_nonneg_left hb (show 0 ≤ t-r by linarith [ht.1]),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ t by linarith [ht.1])]

theorem prepend_side (ha : Prepends B I μ α) (hw : Windows I μ p)
    (hα : 0 < α) (hM : 1 ≤ M) (hN : (4*M)^2 ≤ N) :
    μ.real {ω | sideTest N M (I ω)} ≤ p (log (N/(4*M)^2))/α := by
  let r := (4*M)^2
  have hm : 0 < M := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : 1 ≤ r := one_le_pow₀ (by linarith)
  have hr₂ : √r = 4*M := Real.sqrt_sq (by positivity)
  rw [le_div_iff₀ hα,mul_comm,← hw r N hr hN]
  refine (ha r 0 N hr le_rfl (by positivity) (fun t ↦ 4*M*(1+t))
    (by fun_prop)).trans (measureReal_mono ?_)
  intro ω hω t ht
  obtain ⟨hb,hi,h⟩ := hω
  have ht₀ := sub_nonneg.mpr ht.1
  have ht' := h (t-r) ⟨ht₀,by linarith [ht.2]⟩
  unfold forth at ht'
  rw [show r+(t-r) = t by ring] at ht'
  rw [hr₂] at hb hi
  linarith only [ht',hi,mul_le_mul_of_nonneg_left hb ht₀,
    mul_le_mul_of_nonneg_right hr₁ hm.le,mul_nonneg hm.le ht₀,hm]

#print axioms prepend_integer
#print axioms prepend_central
#print axioms prepend_side
end
end KiwiLean.P4b.Quarter

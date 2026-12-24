import KiwiLean.P4a.CausalLoad
import KiwiLean.P4a.OrdinaryGram
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The two independent copies of the fast noise in the mixed-sign
regime. For H ≤ 1/2 only the first copy is needed. -/
namespace KiwiLean.P4a
open Set MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section

variable {H a w t : ℝ}

def slowValue (H a w t : ℝ) :=
  w * exp (-a*t) - (a*w/balance H)*(slow H t - corr H t)

theorem filtered_reconstruction (h₀ : 1/2 < H) (h₁ : H < 1)
    (ha : 0 < a) (ha' : a ≤ 1) (hw : 0 < w) (ht : 0 ≤ t) :
    CrossKernel (channel H a w) (channel H a w) t (slowValue H a w t) := by
  refine ⟨_,?_,part_sum h₀ h₁ ha ha' hw ht⟩
  intro n
  constructor
  · have h := (response_integrable ha (ha'.trans_lt (rate_gt_one h₁ n)) t).const_mul
      (amplitude H a w n * amplitude H a w n)
    simp_rw [channel,mul_mul_mul_comm (amplitude H a w n) _ (amplitude H a w n),mul_comm
      (response a (rate H n) (_ + t))]
    exact h
  · simp_rw [mul_comm (channel H a w n (_+t))]
    exact channel_integral h₁ ha ha' w t n

theorem slowValue_sum (h₀ : 1/2 < H) (h₁ : H < 1) (ht : 0 ≤ t) :
    slowValue H H (1/2) t + slowValue H (1-H) H t = corr H t := by
  have hp : 0 < H := by linarith
  exact ((part_sum h₀ h₁ hp h₁.le (show (0:ℝ) < 1/2 by norm_num) ht).add
    (part_sum h₀ h₁ (sub_pos.mpr h₁) (by linarith) hp ht)).unique (filtered_series h₀ h₁ ht)

def directPulse (h₀ : 0 < H) (h₁ : H ≤ 1/2) : Causal where
  pulse := ordinaryChannel H
  meas n := by unfold ordinaryChannel impulse; fun_prop
  finite := ⟨_,ordinary_reconstruction h₀ h₁ le_rfl⟩

def slowPulse (h₀ : 1/2 < H) (h₁ : H < 1)
    (ha : 0 < a) (ha' : a ≤ 1) (hw : 0 < w) : Causal where
  pulse := channel H a w
  meas n := by unfold channel response; fun_prop
  finite := ⟨_,filtered_reconstruction h₀ h₁ ha ha' hw le_rfl⟩

abbrev Paired := WithLp 2 (Driving × Driving)

def lampertiLoad (h₀ : 0 < H) (h₁ : H < 1) (s : ℝ) : Paired :=
  if h : H ≤ 1/2 then WithLp.toLp 2 ((directPulse h₀ h).load s,0)
  else WithLp.toLp 2
    ((slowPulse (lt_of_not_ge h) h₁ h₀ h₁.le (show (0:ℝ) < 1/2 by norm_num)).load s,
     (slowPulse (lt_of_not_ge h) h₁ (sub_pos.mpr h₁) (sub_le_self 1 h₀.le) h₀).load s)

theorem lamperti_gram (h₀ : 0 < H) (h₁ : H < 1) (s : ℝ) (ht : 0 ≤ t) :
    ⟪lampertiLoad h₀ h₁ (s+t),lampertiLoad h₀ h₁ s⟫ = corr H t := by
  by_cases h : H ≤ 1/2
  · simp only [lampertiLoad,dite_eq_left h,WithLp.prod_inner_apply,
      inner_zero_right,add_zero]
    exact Causal.inner_load (f := directPulse h₀ h) (g := directPulse h₀ h) ht s
      (ordinary_reconstruction h₀ h ht)
  · simp only [lampertiLoad,dite_eq_right h,WithLp.prod_inner_apply]
    rw [← slowValue_sum (lt_of_not_ge h) h₁ ht]
    exact congrArg₂ (· + ·)
      (Causal.inner_load ht s (filtered_reconstruction (lt_of_not_ge h) h₁ h₀ h₁.le
        (show (0:ℝ) < 1/2 by norm_num) ht))
      (Causal.inner_load ht s (filtered_reconstruction (lt_of_not_ge h) h₁
        (sub_pos.mpr h₁) (sub_le_self 1 h₀.le) h₀ ht))

#print axioms lamperti_gram
end
end KiwiLean.P4a

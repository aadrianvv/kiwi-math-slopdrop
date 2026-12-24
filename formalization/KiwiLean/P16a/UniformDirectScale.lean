module

public import KiwiLean.P16a.UniformDirectCount

/-! Scale comparisons for the uniform logarithmic mesh. -/

@[expose] public section
namespace KiwiLean.P16a.Uniform
open Finset Filter Real

structure Scale (n : ℕ) (δ : ℝ) : Prop where
  base : 2 ≤ n
  big : 1024 ≤ log n
  exp_le : exp 2 ≤ log n
  power : (n:ℝ)^δ = log n
  mesh : 2 ≤ δ * log n

theorem eventually_scale :
    ∀ᶠ n : ℕ in atTop, Scale n (log (log n) / log n) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, ht.eventually_ge_atTop 1024,
    ht.eventually_ge_atTop (exp 2)] with n hn h₁ h₂
  change 1024 ≤ log n at h₁
  change exp 2 ≤ log n at h₂
  have hl : 0 < log n := by linarith
  have hp : 0 < (n:ℝ) := by positivity
  refine ⟨hn, h₁, h₂, ?_, ?_⟩
  · rw [rpow_def_of_pos hp, mul_div_cancel₀ _ hl.ne', exp_log hl]
  · rw [div_mul_cancel₀ _ hl.ne']
    exact (le_log_iff_exp_le hl).mpr h₂

namespace Scale
variable {n J : ℕ} {δ : ℝ} (h : Scale n δ)
include h

theorem one : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from le_trans (by decide) h.base)
theorem pos : 0 < (n:ℝ) := zero_lt_one.trans_le h.one
theorem log_one : 1 ≤ log n := by linarith only [h.big]
theorem delta : 0 < δ := pos_of_mul_pos_left (by linarith only [h.mesh] : 0 < δ*log n)
  (zero_le_one.trans h.log_one)

theorem power_mul (k : ℕ) : (n:ℝ)^((k:ℝ)*δ) = (log n)^k := by
  rw [mul_comm, rpow_mul_natCast h.pos.le, h.power]

theorem power_two : (n:ℝ)^(2*δ) = (log n)^2 := by simpa using h.power_mul 2

theorem bins : (⌈1/δ⌉₊:ℝ) + 2 ≤ log n := by
  have hp := h.delta
  have ht : 1/δ ≤ log n / 2 := by
    rw [div_le_iff₀ hp]; linarith only [h.mesh]
  linarith only [ht,h.big,Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/δ)]

theorem slots {b B : ℝ} (hB : B ≤ 2) (hb : 2*δ ≤ b) : (⌈B/b⌉₊:ℝ) ≤ log n := by
  have hp := h.delta
  have hb' : 0 < b := by linarith
  have ht : B/b ≤ 1/δ := by
    rw [div_le_div_iff₀ hb' hp]; nlinarith
  linarith only [h.bins,(Nat.cast_le (α := ℝ)).mpr (Nat.ceil_mono ht)]

theorem power_slots (hJ : (J:ℝ) ≤ log n) : 16*((J:ℝ)+1) ≤ (n:ℝ)^(2*δ) := by
  rw [h.power_two]
  nlinarith only [h.big,hJ]

theorem small : Thin.Large 0 (2*δ) n := by
  refine ⟨by exact_mod_cast h.base, h.power_slots (by simpa using (zero_le_one.trans h.log_one)), ?_⟩
  rw [h.power_two,Nat.cast_zero]
  nlinarith only [h.big]

theorem large (hJ : (J:ℝ) ≤ log n) : Thin.Large J (5*δ) n := by
  refine ⟨by exact_mod_cast h.base, (h.power_slots hJ).trans ?_, ?_⟩
  · exact rpow_le_rpow_of_exponent_le h.one (by linarith only [h.delta])
  refine le_trans (b := (n:ℝ)^(3*δ)) ?_
    (rpow_le_rpow_of_exponent_le h.one (by linarith only [h.delta]))
  have h₃ : (n:ℝ)^(3*δ) = (log n)^3 := by simpa using h.power_mul 3
  rw [h₃, pow_succ]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans h.log_one)
  nlinarith only [h.big,hJ]

end Scale
end KiwiLean.P16a.Uniform

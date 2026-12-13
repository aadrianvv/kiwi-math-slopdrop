module

public import KiwiLean.P5a.LogCube

/-! # Dyadic occupation budget from the cubic logarithmic bound -/

@[expose] public section
namespace KiwiLean.P5a

open Filter MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- On the squared dyadic horizon the logarithm is proportional to `N`.
The exponent is displayed as twice the fine-bin resolution exponent. -/
theorem ClockLaw.cube_dyadic_root (h : ClockLaw X μ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ B : Set Ω, μ.real B ≤ 1 / 8 ∧
      ∀ ω ∉ B, occupation (clock μ (X 0)) (walk (sample X ω)) ((2^N)^2)
        (-(2^(N+k) : ℤ)) (2^(N+k+1)) ≤ C * (2 : ℝ)^N * (N : ℝ) ^ (2*(3/2 : ℝ)) := by
  have hc := h.cubeConstant_pos
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨cubeConstant μ X * (2 * log 2)^3 * (2 : ℝ)^(k+1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (k+1)] with N hk
  obtain ⟨hn, hH, hH', hL, hd⟩ := dyadic_root_geometry hk
  obtain ⟨B, hb, hu⟩ := h.log_cube_event (-(2^(N+k) : ℤ)) hn hH hH' hL hd
  refine ⟨B, hb.trans (one_div_le_one_div_of_le (by norm_num) ?_), fun ω hω => ?_⟩
  · exact_mod_cast (show 8 ≤ ((2^N : ℕ)^2)^3 from Nat.pow_le_pow_left hn 3)
  · apply (hu ω hω).trans_eq
    rw [show 2 * (3/2 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast]
    push_cast
    rw [log_pow, log_pow, Nat.add_assoc N k 1, pow_add]
    push_cast
    ring

end KiwiLean.P5a

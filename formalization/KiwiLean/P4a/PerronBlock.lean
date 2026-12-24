import KiwiLean.P4a.PerronAsymptotic

/-! Integer powers of a normalized unit-time block satisfy an explicit
operator-norm remainder estimate, including the empty product. -/
namespace KiwiLean.P4a.Perron
open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S}
    {T : ℝ → Op μ} {g f : V μ} {θ δ K : ℝ}

theorem Flow.block_pow (h : Flow T) (θ : ℝ) (n : ℕ) (hn : 0 < n) :
    (exp θ • T 1)^n = rescaled T θ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · simp [hz,rescaled]
    have hn' := Nat.pos_of_ne_zero hz
    rw [pow_succ,ih hn',Nat.cast_succ]
    apply ContinuousLinearMap.ext
    intro x
    rw [h.rescaled_add θ (by positivity) zero_lt_one]
    simp only [rescaled,mul_one]
    rfl

theorem Asymptotic.powers (a : Asymptotic T θ δ K f g) (h : Flow T)
    (n : ℕ) (hn : 0 < n) :
    ‖(exp θ • T 1)^n - rank f g‖ ≤ K * exp (-δ)^n := by
  have hk := a.bound
  rw [h.block_pow θ n hn,← exp_nat_mul,mul_comm (n:ℝ)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [_root_.sub_apply,mul_right_comm K]
  exact a.approx _ (by positivity) x

theorem Flow.block (h : Flow T) :
    ∃ (θ C b : ℝ) (f g : V μ), 0 ≤ θ ∧ 0 < C ∧ 0 < b ∧ b < 1 ∧
      (∀ᵐ w ∂μ, 0 < f w) ∧ (∀ᵐ w ∂μ, 0 < g w) ∧ ⟪g,f⟫ = 1 ∧
      (∀ n : ℕ, ‖(exp θ • T 1)^n - (innerSL ℝ g).smulRight f‖ ≤ C * b^n) ∧
      ∀ s : ℝ, 0 < s → ∀ x, ⟪g,T s x⟫ = exp (-θ*s) * ⟪g,x⟫ := by
  obtain ⟨θ,δ,K,f,g,a⟩ := h.asymptotic
  let C := max K ‖(1 : Op μ) - rank f g‖
  refine ⟨θ,C,exp (-δ),f,g,a.rate,a.bound.trans_le (le_max_left _ _),exp_pos _,
    exp_lt_one_iff.mpr (neg_lt_zero.mpr a.decay),a.f_pos,a.g_pos,a.cross,
    ?_,fun _ hs ↦ a.left h hs⟩
  intro n
  rcases Nat.eq_zero_or_pos n with hz|hn
  · rw [hz,pow_zero,pow_zero,mul_one]
    exact le_max_right _ _
  exact (a.powers h n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

#print axioms Flow.block
end
end KiwiLean.P4a.Perron

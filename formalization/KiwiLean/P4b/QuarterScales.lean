import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Scale separation with N=m^k, M=m and the (k+1)st local moment.
For every fixed integer k ≥ 3 the expected bad count tends to zero. -/
namespace KiwiLean.P4b.Quarter
open Filter Real
noncomputable section

def ContactBounds (p : ℝ → ℝ) : Prop :=
  ∃ α b : ℝ, 0 < α ∧ 0 < b ∧ ∀ q : ℕ, 4 ≤ q →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ M : ℝ, 1 ≤ M → (4*M)^2 ≤ N →
      (2*(N:ℝ)+1)*((α*p (log (2*N)))^2-C/M^q) ≤ √N*M+1 ∧
      √N*(b-(2*(N:ℝ)+1)*(C/M^q)) ≤ M*((2*(N:ℝ)+1)*(p (log (N/(4*M)^2))/α)^2)

theorem scales {p : ℝ → ℝ} (h : ContactBounds p) :
    ∃ α b : ℝ, 0 < α ∧ 0 < b ∧ ∀ k : ℕ, 3 ≤ k →
    ∀ᶠ m : ℕ in atTop,
      (m:ℝ)^k * (α*p (log (2*(m:ℝ)^k)))^2 ≤ 3*√((m:ℝ)^k)*m ∧
      √((m:ℝ)^k)*(b/2) ≤ 3*(m:ℝ)*(m:ℝ)^k*(p (log ((m:ℝ)^k/(4*(m:ℝ))^2))/α)^2 := by
  obtain ⟨α,b,ha,hb,hq⟩ := h
  refine ⟨α,b,ha,hb,?_⟩
  intro k hk
  obtain ⟨C,hC,hc⟩ := hq (k+1) (by omega)
  have ht : Tendsto (fun m : ℕ ↦ 3*C/(m:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (16:ℕ),ht.eventually (gt_mem_nhds
    (show (0:ℝ) < min 1 (b/2) by positivity))] with m hm he
  have hm₀ : (16:ℝ) ≤ m := by exact_mod_cast hm
  have hm₁ : (1:ℝ) ≤ m := by linarith
  have hm₂ : (0:ℝ) < m := by linarith
  have hx : (4*(m:ℝ))^2 ≤ (m:ℝ)^k := by
    refine le_trans ?_ (pow_le_pow_right₀ hm₁ hk)
    nlinarith only [mul_le_mul_of_nonneg_right hm₀ (sq_nonneg (m:ℝ))]
  have hn : 2 ≤ m^k := by
    refine le_trans (show 2 ≤ m by omega) ?_
    simpa using pow_le_pow_right₀ (show 1 ≤ m by omega) (show 1 ≤ k by omega)
  have hn₀ : (2:ℝ) ≤ (m:ℝ)^k := by exact_mod_cast hn
  have hh := hc (m^k) hn m hm₁ (by simpa using hx)
  push_cast at hh
  have hu : (2*(m:ℝ)^k+1)*(C/(m:ℝ)^(k+1)) ≤ 3*C/(m:ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (show 2*(m:ℝ)^k+1 ≤ 3*(m:ℝ)^k by linarith) (by positivity)) (le_of_eq ?_)
    rw [pow_succ]
    field_simp
  have hl := hu.trans (lt_min_iff.mp he).1.le
  have hr := hu.trans (lt_min_iff.mp he).2.le
  have ht₀ : 1 ≤ √((m:ℝ)^k)*m :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith)) hm₁
  constructor
  · have hs : 0 ≤ ((m:ℝ)^k+1)*(α*p (log (2*(m:ℝ)^k)))^2 := by positivity
    linarith only [hh.1,hl,ht₀,hs]
  refine (mul_le_mul_of_nonneg_left (show b/2 ≤ b-(2*(m:ℝ)^k+1)*(C/(m:ℝ)^(k+1)) by linarith)
    (sqrt_nonneg _)).trans (hh.2.trans ?_)
  rw [← mul_assoc,show 3*(m:ℝ)*(m:ℝ)^k = (m:ℝ)*(3*(m:ℝ)^k) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hm₂.le)
    (sq_nonneg _)

#print axioms scales
end
end KiwiLean.P4b.Quarter

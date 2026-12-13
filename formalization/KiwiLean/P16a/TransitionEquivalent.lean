module

public import KiwiLean.P16a.TransitionScale
public import KiwiLean.P16a.TransitionMargin
public import KiwiLean.P16a.DenseSecond
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! The two branches of the transition equivalent. The threshold is where
the quadratic constraint first requires a coefficient greater than four. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter Real Asymptotics Topology
open scoped Nat.Prime

/-- Leading coefficient on the scale U/log U, for 0 < c < √2. -/
noncomputable def transitionConstant (c : ℝ) : ℝ :=
  if c ≤ (2*√2+√6)/4 then 4 else 1/(2*√2*c-2*c^2)

namespace Transition

private lemma branch {c : ℝ} (hc : 0 < c) (hc' : c < √2)
    (h : (2*√2+√6)/4 < c) :
    1/√2 < c ∧ 0 < 2*√2*c-2*c^2 ∧ 2*√2*c-2*c^2 < 1/4 := by
  have h₂ := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h₆ := sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have hsq := pow_lt_pow_left₀ (by linarith only [h] : √6 < 4*c-2*√2) (sqrt_nonneg _) (by decide : 2 ≠ 0)
  refine ⟨?_,?_,?_⟩
  · have hh : √2/2 < c := by linarith only [h, sqrt_nonneg 6]
    exact lt_of_eq_of_lt ((div_eq_iff (by positivity : √2 ≠ 0)).mpr (by linarith only [h₂])) hh
  · linarith only [mul_lt_mul_of_pos_right hc' hc]
  · linarith only [hsq,h₂,h₆]

/-- Every larger coefficient satisfies the strict quadratic constraint. -/
lemma profile {c K : ℝ} (hc : 0 < c) (hc' : c < √2) (hk : transitionConstant c < K) :
    4 < K ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 2*c^2*x*(1-x)+x/K < 1 := by
  unfold transitionConstant at hk
  split at hk
  · rename_i h
    exact ⟨hk,transition_hm hc h hk⟩
  rename_i h
  obtain ⟨_,hd,hd'⟩ := branch hc hc' (lt_of_not_ge h)
  refine ⟨lt_trans ((lt_div_iff₀ hd).mpr (by linarith only [hd'])) hk, ?_⟩
  intro x hx _
  rcases hx.eq_or_lt with h₀ | h₀
  · rw [← h₀]; norm_num
  have h₁ := div_lt_div_of_pos_left h₀ (by positivity) hk
  rw [div_div_eq_mul_div, div_one] at h₁
  calc
    _ < 2*c^2*x*(1-x) + x*(2*√2*c-2*c^2) := add_lt_add_right h₁ _
    _ = 1-(√2*c*x-1)^2 := by
      rw [sub_sq, mul_pow, mul_pow, sq_sqrt (by norm_num)]
      ring
    _ ≤ 1 := sub_le_self _ (sq_nonneg _)

end Transition

lemma transitionConstant_ge_four {c : ℝ} (hc : 0 < c) (hc' : c < √2) :
    4 ≤ transitionConstant c := by
  unfold transitionConstant
  split
  · exact le_rfl
  rename_i h
  obtain ⟨_,hd,hd'⟩ := Transition.branch hc hc' (lt_of_not_ge h)
  exact (le_div_iff₀ hd).mpr (by linarith only [hd'])

/-- The transition equivalent follows by approaching the leading coefficient
from both sides. The two-support construction provides the first branch,
and alteration provides the second. -/
theorem transition_equivalent_of
    (transition_upper : ∀ {t : ℕ → ℕ} {c K : ℝ}, 0 < c → c < √2 → 4 < K →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → 2*c^2*x*(1-x)+x/K < 1) →
      (∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ t n ≤ n) →
      Tendsto (fun n : ℕ => log ((n:ℝ)/t n)/√(log n*log (log n))) atTop (𝓝 c) →
      ∀ᶠ n : ℕ in atTop, let U := log ((n:ℝ)/t n)
        f (π n+t n) n ≤ ⌈K*(U/log U)⌉₊)
    (alteration_branch : ∀ {t : ℕ → ℕ} {c K : ℝ}, 1/√2 < c → c < √2 → 0 < K →
      K*(2*√2*c-2*c^2) < 1 → (∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ t n ≤ n) →
      Tendsto (fun n : ℕ => log ((n:ℝ)/t n)/√(log n*log (log n))) atTop (𝓝 c) →
      ∀ᶠ n : ℕ in atTop, let U := log ((n:ℝ)/t n)
        K*(U/log U) ≤ (f (π n+t n) n:ℝ))
    {t : ℕ → ℕ} {c : ℝ} (hc : 0 < c) (hc' : c < √2)
    (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ t n ≤ n)
    (hu : Tendsto (fun n : ℕ => log ((n:ℝ)/t n)/√(log n*log (log n))) atTop (𝓝 c)) :
    (fun n => (f (π n+t n) n:ℝ)) ~[atTop] (fun n : ℕ =>
      let U := log ((n:ℝ)/t n)
      transitionConstant c * (U/log U)) := by
  obtain ⟨hj,hl,_,_,_,hh⟩ := transition_scale hc hu
  let C := transitionConstant c
  let H (n : ℕ) := log ((n:ℝ)/t n)/log (log ((n:ℝ)/t n))
  have hc₀ : 0 < C := lt_of_lt_of_le (by norm_num) (transitionConstant_ge_four hc hc')
  apply isLittleO_iff.mpr
  intro δ hd
  have hdC := mul_pos hd hc₀
  have lower : ∀ᶠ n : ℕ in atTop, (1-δ)*C*H n ≤ (f (π n+t n) n:ℝ) := by
    by_cases h : c ≤ (2*√2+√6)/4
    · have hC : C = 4 := ite_eq_left h
      rw [hC]
      filter_upwards [dense_second_lower ht hj hl hd] with n hn
      rwa [← mul_div_assoc]
    obtain ⟨ha,hb,_⟩ := Transition.branch hc hc' (lt_of_not_ge h)
    obtain ⟨k,hk,hk'⟩ := exists_between (show max 0 ((1-δ)*C) < C from
      max_lt hc₀ (by linarith only [hdC]))
    have hC : C = 1/(2*√2*c-2*c^2) := ite_eq_right h
    rw [hC] at hk'
    obtain ⟨hk₀,hk₁⟩ := max_lt_iff.mp hk
    filter_upwards [alteration_branch ha hc' hk₀ ((lt_div_iff₀ hb).mp hk') ht hu,
      hh.eventually_ge_atTop 0] with n hn hn'
    exact (mul_le_mul_of_nonneg_right hk₁.le hn').trans hn
  let K := C+δ*C/2
  have hk : C < K := lt_add_of_pos_right _ (by positivity)
  obtain ⟨hk',hm⟩ := Transition.profile hc hc' hk
  have hK := hc₀.trans hk
  filter_upwards [transition_upper hc hc' hk' hm ht hu, lower, hh.eventually_gt_atTop 0,
    hh.eventually_ge_atTop (2/(δ*C))] with n hupper hlower hn hlarge
  change 0 < H n at hn
  have h₁ : 2 ≤ H n * (δ*C) := (div_le_iff₀ hdC).mp hlarge
  have h₂ : (f (π n+t n) n:ℝ) < K*H n + 1 :=
    (Nat.cast_le.mpr hupper).trans_lt (Nat.ceil_lt_add_one (mul_pos hK hn).le)
  change ‖(f (π n+t n) n:ℝ) - C*H n‖ ≤ δ * ‖C*H n‖
  rw [norm_eq_abs, norm_eq_abs, abs_of_pos (mul_pos hc₀ hn), abs_le]
  unfold K at h₂
  constructor <;> linarith only [h₁,h₂,hlower]

end KiwiLean.P16a

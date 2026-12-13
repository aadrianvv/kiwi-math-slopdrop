module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Uniform slack for the quadratic constraint in the transition range. -/

@[expose] public section
namespace KiwiLean.P16a
open Set Real

/-- The strict constraint on the unit interval persists under a small
increase in both the coefficient and the right endpoint. -/
theorem transition_margin {c K : ℝ} (hc : 0 < c) (hc' : c < √2) (hk : 4 < K)
    (hm : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 2*c^2*x*(1-x)+x/K < 1) :
    ∃ D ε : ℝ, 2*c^2 < D ∧ D < 4 ∧ 0 < ε ∧ ε < 1/10 ∧ 4*(1+2*ε) < K ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1+ε → D*x*(1-x+4*ε)+x/K ≤ 1-4*ε := by
  let g (x : ℝ) := 2*c^2*x*(1-x)+x/K
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hg.continuousOn
  have hy' : g y < 1 := hm _ hy.1 hy.2
  have hc₂ : 2*c^2 < 4 := by
    have h := (sq_lt_sq₀ hc.le (sqrt_nonneg _)).mpr hc'
    rw [sq_sqrt (by norm_num)] at h
    linarith
  obtain ⟨ε,he,hsmall⟩ := exists_between (show (0:ℝ) <
      min (min (4-2*c^2) ((K-4)/8)) (min (1/100) ((1-g y)/21)) by
    exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by norm_num) (by linarith)))
  simp only [lt_min_iff] at hsmall
  obtain ⟨⟨he₁,he₂⟩,he₃,he₄⟩ := hsmall
  let D := 2*c^2 + ε
  have hd : D < 4 := by unfold D; linarith only [he₁]
  have hd' : 0 < D := by unfold D; positivity
  refine ⟨D, ε, lt_add_of_pos_right _ he, hd, he, by linarith only [he₃],
    by linarith only [he₂], ?_⟩
  intro x hx hx'
  rcases le_total x 1 with h | h
  · have h₁ : ε*x*(1-x) ≤ ε := by
      exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ hx)).trans
        (mul_le_of_le_one_right he.le h)
    have h₂ : D*x*ε ≤ 4*ε := mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right hd'.le h).trans hd.le) he.le
    calc
      _ = g x + ε*x*(1-x) + 4*(D*x*ε) := by unfold D g; ring
      _ ≤ g y + ε + 4*(4*ε) := by
        have h₃ : g x ≤ g y := hmax ⟨hx,h⟩
        linarith only [h₁,h₂,h₃]
      _ ≤ 1-4*ε := by linarith only [he₄]
  · have h₁ : D*x ≤ 4*2 :=
      mul_le_mul hd.le (by linarith only [hx',he₃]) hx (by norm_num)
    have h₂ : D*x*(1-x+4*ε) ≤ 4*2*(4*ε) :=
      (mul_le_mul_of_nonneg_left (by linarith only [h] : 1-x+4*ε ≤ 4*ε)
        (by positivity : 0 ≤ D*x)).trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
    have h₃ : x/K ≤ x/4 := div_le_div_of_nonneg_left hx (by norm_num) hk.le
    linarith only [h₂,h₃,hx',he₃]

lemma transition_lt_sqrt_two : (2*√2+√6)/4 < √2 := by
  have h : √6 < 2*√2 := by
    rw [← sq_lt_sq₀ (sqrt_nonneg _) (by positivity), mul_pow,
      sq_sqrt (by norm_num), sq_sqrt (by norm_num)]
    norm_num
  linarith

/-- At the endpoint the quadratic for K = 4 is one minus a square.
Increasing K gives strict inequality at each positive x. -/
theorem transition_hm {c K : ℝ} (hc : 0 < c) (hc' : c ≤ (2*√2+√6)/4) (hk : 4 < K) :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 2*c^2*x*(1-x)+x/K < 1 := by
  let a := (2*√2+√6)/4
  let b := √2*a
  have hb : (b-1)^2 = 3/4 := by
    have he : b-1 = √2*√6/4 := by
      unfold b a
      nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [he, div_pow, mul_pow, sq_sqrt (by norm_num), sq_sqrt (by norm_num)]
    norm_num
  have hb' : b^2 = 2*a^2 := by unfold b; rw [mul_pow, sq_sqrt (by norm_num)]
  intro x hx hx'
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    norm_num
  have h₁ : 2*c^2*x*(1-x) ≤ 2*a^2*x*(1-x) := by
    have hs : c^2 ≤ a^2 := pow_le_pow_left₀ hc.le hc' 2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by norm_num)) hx) (sub_nonneg.mpr hx')
  calc
    _ < 2*a^2*x*(1-x)+x/4 := add_lt_add_of_le_of_lt h₁
      (div_lt_div_of_pos_left h (by norm_num) hk)
    _ = 1-(b*x-1)^2 := by
      rw [← hb']
      linarith only [congrArg (fun z : ℝ => z*x) hb]
    _ ≤ 1 := sub_le_self _ (sq_nonneg _)

end KiwiLean.P16a

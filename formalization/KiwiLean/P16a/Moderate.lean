module

public import KiwiLean.P16a.Support
public import KiwiLean.P16a.Exponent
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! The near-one profile and the moderate-deviation equivalent. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter Real Asymptotics Topology
open scoped Nat.Prime

/-- At distance x from one, rounding 2/x up gives the lower estimate.
The continuous quadratic maximum bounds every arity from above. -/
theorem B_near_one {x : ℝ} (hx : 0 < x) (hu : x < 1/2) :
    x^2/4 ≤ B (1-x) ∧ B (1-x) ≤ x^2/(4*(1-2*x)) := by
  rw [B_eq_D (by linarith : 7/15 ≤ 1-x)]
  constructor
  · let r := ⌈2/x⌉₊
    have hlo : 2/x ≤ (r:ℝ) := Nat.le_ceil _
    have hhi : (r:ℝ) < 2/x + 1 := Nat.ceil_lt_add_one (by positivity)
    have hr' : 3 ≤ (r:ℝ) := by
      exact le_trans ((le_div_iff₀ hx).mpr (by linarith)) hlo
    have hr : 3 ≤ r := by exact_mod_cast hr'
    have h₀ : 0 < (r:ℝ) := by linarith
    have h₁ : 1/(r:ℝ) ≤ x/2 := by
      rw [div_le_div_iff₀ h₀ (by norm_num)]
      linarith only [(div_le_iff₀ hx).mp hlo]
    have h₂ : ((r:ℝ)-2)*x ≤ 2 := (le_div_iff₀ hx).mp (by linarith only [hhi])
    refine le_trans ?_ (term_le_D (1-x) hr)
    rw [term,le_div_iff₀ (by linarith)]
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hx.le]
  rw [D_le_iff_budget]
  intro r hr
  have hr' : 3 ≤ (r:ℝ) := by exact_mod_cast hr
  have h₀ : 0 < (r:ℝ) := by linarith
  have h₁ : 0 < 1-2*x := by linarith
  by_cases hs : 1/(r:ℝ) < x
  · have h₂ : 1 < x*(r:ℝ) := (div_lt_iff₀ h₀).mp hs
    have h₃ : x - 1/(r:ℝ) ≤ (r:ℝ)*x^2/4 := by
      field_simp
      linarith only [sq_nonneg (x*r-2)]
    have h₄ : (r:ℝ)*x^2/4 ≤ ((r:ℝ)-2) * (x^2/(4*(1-2*x))) := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right h₂.le (sq_nonneg x)]
    linarith only [h₃.trans h₄]
  have hp : 0 ≤ ((r:ℝ)-2) * (x^2/(4*(1-2*x))) :=
    mul_nonneg (by linarith) (by positivity)
  linarith only [le_of_not_gt hs,hp]

private theorem moderate_ratio_bound {L J U z : ℝ} (hL : 0 < L)
    (hJ : 0 ≤ J) (hU : 0 < U) (hu : U/L < 1/2)
    (hz : |z - L * B (1-U/L)| ≤ 200000 * J) :
    1 - 800000 * (√(L*J)/U)^2 ≤ z / (U^2 / (4*L)) ∧
    z / (U^2 / (4*L)) ≤ 1 / (1-2*(U/L)) + 800000 * (√(L*J)/U)^2 := by
  obtain ⟨hl,hh⟩ := B_near_one (div_pos hU hL) hu
  obtain ⟨hzl,hzh⟩ := abs_le.mp hz
  have he : 800000 * (√(L*J)/U)^2 * (U^2 / (4*L)) = 200000*J := by
    rw [div_pow,sq_sqrt (mul_nonneg hL.le hJ)]
    field_simp
    ring
  have h₁ : U^2 / (4*L) = L * ((U/L)^2/4) := by field_simp
  have h₂ : 1 / (1-2*(U/L)) * (U^2 / (4*L)) =
      L * ((U/L)^2 / (4*(1-2*(U/L)))) := by rw [h₁,div_eq_mul_inv ((U/L)^2) (4*(1-2*(U/L))),mul_inv]; ring
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), sub_mul, add_mul, he, one_mul, h₂,h₁]
  exact ⟨by linarith only [hzl,mul_le_mul_of_nonneg_left hl hL.le],
    by linarith only [hzh,mul_le_mul_of_nonneg_left hh hL.le]⟩

/-- For U = log(n/t) between the two specified scales, the logarithmic
error in the uniform estimate is negligible relative to U²/(4 log n). -/
theorem moderate_equivalent_of_uniform_log
    (hlog : ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → π n + t < n →
      |log (f (π n+t) n) - log n * B (log t / log n)| ≤ 200000 * log (log n))
    {t : ℕ → ℕ} (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ π n + t n < n)
    (hlo : (fun n : ℕ => √(log n * log (log n))) =o[atTop]
      (fun n => log ((n:ℝ) / t n)))
    (hhi : (fun n : ℕ => log ((n:ℝ) / t n)) =o[atTop] (fun n => log n)) :
    (fun n : ℕ => log (f (π n + t n) n)) ~[atTop]
      (fun n => log ((n:ℝ) / t n)^2 / (4 * log n)) := by
  have hx := hhi.tendsto_div_nhds_zero
  have he := (hlo.tendsto_div_nhds_zero.pow 2).const_mul 800000
  have h₁ := tendsto_const_nhds (α := ℕ) (f := atTop) (x := (1:ℝ))
  have hl := h₁.sub he
  have hu := (h₁.div (h₁.sub (hx.const_mul 2)) (by norm_num)).add he
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, div_one, add_zero] at hl hu
  apply isEquivalent_of_tendsto_one
  have hb : ∀ᶠ n : ℕ in atTop,
      1 - 800000 * (√(log n * log (log n)) / log ((n:ℝ) / t n))^2 ≤
        log (f (π n + t n) n) / (log ((n:ℝ) / t n)^2 / (4 * log n)) ∧
      log (f (π n + t n) n) / (log ((n:ℝ) / t n)^2 / (4 * log n)) ≤
        1 / (1-2*(log ((n:ℝ) / t n) / log n)) +
          800000 * (√(log n * log (log n)) / log ((n:ℝ) / t n))^2 := by
    filter_upwards [ht, hlog, hx.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with n htn hz hu' hL
    obtain ⟨htn,hk⟩ := htn
    have ht' : 0 < (t n:ℝ) := Nat.cast_pos.mpr htn
    have htn' : (t n:ℝ) < n := Nat.cast_lt.mpr (by omega)
    have hU := log_pos ((one_lt_div ht').mpr htn')
    change 1 ≤ log n at hL
    have hL' := zero_lt_one.trans_le hL
    apply moderate_ratio_bound hL' (log_nonneg hL) hU hu'
    rw [log_div (ht'.trans htn').ne' ht'.ne', sub_div, div_self hL'.ne', sub_sub_cancel]
    exact hz (t n) htn hk
  exact hl.squeeze' hu (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end KiwiLean.P16a

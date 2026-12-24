module

public import KiwiLean.P16a.SharpPairCore

/-! Prime pairs with product above n must have large total rank.
The only analytic input is arbitrary inverse-logarithmic accuracy for θ. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real Chebyshev
open scoped Nat.Prime

namespace SharpPair

private lemma error_bound {A : ℕ} {u X S : ℝ}
    (hl : 3200*4^A ≤ log X) (hu : 0 < log u) (hv : u ≤ 100*X)
    (hlog : log X ≤ 2*log u) (hs : X ≤ 2*S*log X) (hs' : 0 ≤ S) :
    u/(log u)^(A+2) ≤ (S/(2*log X)^A)/4 := by
  have hp : 0 < log X := lt_of_lt_of_le (by positivity) hl
  have hk : (2*log X)^A ≤ 4^A * (log u)^A := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hlog]) A
  have he : 800*(log X)*4^A ≤ (log u)^2 := by
    have hu' := pow_le_pow_left₀ hp.le hlog 2
    linarith only [hu',mul_le_mul_of_nonneg_left hl hp.le]
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 4*(100*(2*S*log X)) * (4^A*(log u)^A) :=
      mul_le_mul (by linarith only [hv,hs]) hk (by positivity) (by positivity)
    _ = S * ((log u)^A*(800*log X*4^A)) := by ring
    _ ≤ _ := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) hs'

private lemma uniform_error
    (htheta : ∀ A : ℕ, ∀ᶠ X : ℝ in atTop, |theta X-X| ≤ X/(log X)^A) (A : ℕ) :
    ∀ᶠ X : ℝ in atTop, 0 < X ∧ 0 < log X ∧
      ∀ u : ℝ, X/100 ≤ u → u ≤ 100*X →
      2 ≤ log u ∧ |theta u-u| ≤ (count X/(2*log X)^A)/4 := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (htheta (A+2))
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (100*B),
    tendsto_log_atTop.eventually_ge_atTop 200, tendsto_log_atTop.eventually_ge_atTop (3200*4^A),
    htheta 1] with X hX hb hl hk ht
  have hp : 0 < log X := by linarith
  have hs : X ≤ 2*count X*log X := by
    have hh := (abs_le.mp ht).1
    rw [pow_one] at hh
    have he : X/log X ≤ X/2 := div_le_div_of_nonneg_left hX.le (by norm_num) (by linarith)
    unfold count
    linarith only [hh,he,theta_le_pi_mul_log' X]
  refine ⟨hX,hp,?_⟩
  intro u hu hv
  have hh := log_le_log (by positivity) hu
  rw [log_div hX.ne' (by norm_num)] at hh
  have hc := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)
  have hu' : 2 ≤ log u := by linarith only [hh,hc,hl]
  refine ⟨hu',(hB u (by linarith only [hu,hb])).trans ?_⟩
  exact error_bound hk (by linarith) hv (by linarith only [hh,hc,hl]) hs (Nat.cast_nonneg _)

end SharpPair
open SharpPair

/-- An inverse-logarithmic error bound for the sum of ranks of any pair
in the fixed square-root window whose product would exceed n. -/
theorem sharp_pair
    (htheta : ∀ A : ℕ, ∀ᶠ X : ℝ in atTop, |theta X-X| ≤ X/(log X)^A) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℕ, n < x*y →
      (x:ℝ) ≤ 100 * √(n:ℝ) → (y:ℝ) ≤ 100 * √(n:ℝ) →
      (2:ℝ) * π (Nat.sqrt n) - (π (Nat.sqrt n):ℝ)/(log n)^A ≤ (π x:ℝ) + π y := by
  have h := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (uniform_error htheta A)] with n hn
  let X := √(n:ℝ)
  obtain ⟨hX,hl,herr⟩ := hn
  change 0 < X at hX
  change 0 < log X at hl
  let E := (count X/(2*log X)^A)/4
  have he : 0 ≤ E := by unfold E count; positivity
  have h₀ : |theta X-X| ≤ E := (herr X (by change X/100 ≤ X; linarith)
    (by change X ≤ 100*X; linarith)).2
  have ordered (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hu : y ≤ 100*X) (hp : X^2 ≤ x*y) :
      2*count X - 4*E ≤ count x + count y := by
    rcases le_total X x with h₁ | h₁
    · linarith only [count_mono h₁,count_mono (h₁.trans hxy),he]
    have hx' : X/100 ≤ x := by
      apply (mul_le_mul_iff_left₀ hX).mp
      linarith only [hp,mul_le_mul_of_nonneg_left hu hx]
    have h₂ : X ≤ y := (sq_le_sq₀ hX.le (hx.trans hxy)).mp
      (hp.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hxy (hx.trans hxy)))
    obtain ⟨hxlog,hxe⟩ := herr x hx' (hxy.trans hu)
    exact SharpPair.compare ((by positivity : 0 < X/100).trans_le hx') hxlog h₁ h₂ hp he
      hxe (herr y (hx'.trans hxy) hu).2 h₀
  intro x y hp hx hy
  have hu : X^2 ≤ (x:ℝ)*y := by
    rw [show X^2 = (n:ℝ) from sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast hp.le
  have hv : 2*count X - 4*E ≤ count x + count y := by
    rcases le_total (x:ℝ) y with hxy | hxy
    · exact ordered x y (by positivity) hxy hy hu
    rw [add_comm]
    exact ordered y x (by positivity) hxy hx (by rwa [mul_comm])
  unfold E count X at hv
  rw [nat_floor_real_sqrt_eq_nat_sqrt,log_sqrt (Nat.cast_nonneg _),mul_div_cancel₀ _ (by norm_num),
    mul_div_cancel₀ _ (by norm_num),Nat.floor_natCast,Nat.floor_natCast] at hv
  exact hv

end KiwiLean.P16a

module

public import KiwiLean.P16a.CriticalPoolSupply

/-! Convert the logarithmic estimates into a restricted pool and the
finite moment bounds required for alteration. -/

@[expose] public section
namespace KiwiLean.P16a.Critical
open Finset Real

theorem alteration_pool {n t r S : ℕ} {μ B Z : ℝ} (hn : 0 < n) (ht : 0 < t)
    (hr : 2 ≤ r) (hμ : 512 ≤ μ) (hrμ : 2*(r:ℝ) ≤ μ) (he : (r:ℝ)*μ = log n)
    (hb : μ+r+1 ≤ B) (hd : (r:ℝ)*log (64*μ) ≤ B)
    (hbt : B ≤ log t) (hx : log 4 + log t + B ≤ log n)
    (hs : 2*B + log 8 + S*log 2 ≤ log ((n:ℝ)/t) + Z) :
    ∃ (P : Finset ℕ) (X : Finset (Finset ℕ)), P ⊆ Nat.primesLE n ∧
      X ⊆ P.powersetCard r ∧ (∀ A ∈ X, (∏ p ∈ A, p) ≤ n) ∧
      P.card ≤ t ∧ 4*t ≤ X.card ∧
      ((P.card:ℝ)+1)*(4*t)*2^S ≤ (X.card:ℝ)*exp Z := by
  obtain ⟨P,X,hP,hp,hX,hprod,hc⟩ := pool_supply hn hr hμ hrμ he.le
  have hm : 0 < μ := by linarith
  have hp' := hp.trans (exp_le_exp.mpr hb)
  have hc' : exp (log n - B) ≤ X.card := by
    refine le_trans ?_ hc
    rw [le_div_iff₀ (by positivity),← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_exp, log_pow, log_exp]
    linarith only [hd,he]
  refine ⟨P,X,hP,hX,hprod,?_,?_,?_⟩
  · exact Nat.cast_le.mp (hp'.trans ((le_log_iff_exp_le (by positivity)).mp hbt))
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    refine le_trans ?_ hc'
    rw [← log_le_log_iff (by positivity) (by positivity), log_exp,
      log_mul (by positivity) (by positivity)]
    linarith only [hx]
  have h₁ : (P.card:ℝ)+1 ≤ 2*exp B := by
    have hu : 0 ≤ B := le_trans (by positivity) hb
    linarith only [hp',one_le_exp_iff.mpr hu]
  calc
    _ ≤ 2 * exp B * (4*t) * 2^S := by gcongr
    _ = exp B * 8 * t * 2^S := by ring
    _ ≤ exp (log n - B)*exp Z := by
      rw [← log_le_log_iff (by positivity) (by positivity)]
      repeat' rw [log_mul (by positivity) (by positivity)]
      simp only [log_pow,log_exp]
      rw [log_div (by positivity) (by positivity)] at hs
      linarith only [hs]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc' (exp_pos _).le

lemma alteration_sum {t S : ℕ} {Z : ℝ} (ht : 0 < t)
    (hs : log ((S:ℝ)+1) + ((S:ℝ)+1)*Z < log t) :
    ((S:ℝ)+1)*(exp Z)^(S+1) < t := by
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_exp,Nat.cast_add_one]
  exact hs

end KiwiLean.P16a.Critical

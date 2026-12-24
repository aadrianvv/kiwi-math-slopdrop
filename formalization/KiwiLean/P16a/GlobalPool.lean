module

public import KiwiLean.P16a.CriticalPoolSupply
public import KiwiLean.P16a.GlobalRandom

/-! Restricted prime pools with a logarithmic loss uniform in the arity. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Real
open scoped Nat.Prime

private lemma global_pool_budget {r : ℕ} {L J d μ T : ℝ} (hJ : J = log L)
    (hj : 1000 ≤ J) (hd : J/2 ≤ d) (hr : 3 ≤ r) (he : (r:ℝ)*μ = L)
    (hu : L-T = μ+J+((r:ℝ)-2)*d) (hm : ((r:ℝ)-4/3)*d ≤ μ)
    (hm' : μ ≤ ((r:ℝ)+1)*d) :
    12*log 2 + (μ+r+1-log μ) + T + ((r:ℝ)-2)*(d-log d-1000) +
      r*log (64*μ) + r ≤ L + r*log r := by
  have hr' : 3 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr₀ : 0 < (r:ℝ) := by linarith
  have hd₀ : 0 < d := by linarith
  have hdμ : d ≤ μ := (le_mul_of_one_le_left hd₀.le (by linarith : 1 ≤ (r:ℝ)-4/3)).trans hm
  have hμ := hd₀.trans_le hdμ
  have hμL : μ ≤ L := he ▸ le_mul_of_one_le_left hμ.le (by linarith : 1 ≤ (r:ℝ))
  have hlogs : 2*log d ≤ log μ + J := by
    linarith only [log_le_log hd₀ hdμ,log_le_log hd₀ (hdμ.trans hμL),hJ]
  have h₀ : μ ≤ 2*(r:ℝ)*d :=
    hm'.trans (mul_le_mul_of_nonneg_right (by linarith) hd₀.le)
  have h₁ := log_le_log hμ h₀
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at h₁
  have h₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₃ : log (64*μ) ≤ 7 + log r + log d := by
    rw [log_mul (by norm_num) hμ.ne',show (64:ℝ) = 2^6 by norm_num,log_pow,Nat.cast_ofNat]
    linarith only [h₁,h₂]
  linarith only [mul_le_mul_of_nonneg_left h₃ hr₀.le,h₂,hu,hlogs,hr']

private lemma global_pool_moment {r X : ℕ} {L μ T Z : ℝ} (hr : 3 ≤ r) (hμ : 0 < μ)
    (hX : exp L / (64*μ)^r ≤ X)
    (hb : 12*log 2 + (μ+r+1-log μ) + T + ((r:ℝ)-2)*Z +
      r*log (64*μ) + r ≤ L + r*log r) :
    (2:ℝ)^12 * exp (μ+r+1-log μ) * exp T * (exp Z)^(r-2) ≤ (X:ℝ)*r.factorial := by
  have hr₀ : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  have h : (2:ℝ)^12 * exp (μ+r+1-log μ) * exp T * (exp Z)^(r-2) *
      (64*μ)^r * exp r ≤ exp L * (r:ℝ)^r := by
    rw [← log_le_log_iff (by positivity) (by positivity)]
    repeat' rw [log_mul (by positivity) (by positivity)]
    simp only [log_pow, log_exp,Nat.cast_sub (by omega : 2 ≤ r),Nat.cast_ofNat]
    linarith only [hb]
  have hf := (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp (r:ℝ) hr₀.le r)
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (64*μ)^r * exp r)).mp
  rw [← mul_assoc]
  refine h.trans ((mul_le_mul ((div_le_iff₀ (by positivity)).mp hX) hf
    (by positivity) (by positivity)).trans_eq ?_)
  ring

/-- Uniform logarithmic loss for the prime pool construction. Retaining
the prime-count denominator and the factorial in the sampling bound
absorbs the two missing powers of the target size. -/
theorem global_pool_lower {n t r : ℕ} {L J d μ : ℝ} (hn : 1 < n) (ht : 1 ≤ t)
    (hL : L = log n) (hJ : J = log L) (hj : 1000 ≤ J) (hd : J/2 ≤ d) (hr : 3 ≤ r)
    (he : (r:ℝ)*μ = L) (hu : L-log t = μ+J+((r:ℝ)-2)*d)
    (hm : ((r:ℝ)-4/3)*d ≤ μ) (hm' : μ ≤ ((r:ℝ)+1)*d)
    (ht' : μ+r+1 ≤ log t) (hx : log 2 + log t + r * log (64*μ) ≤ L)
    (hp : 512 ≤ μ) (hp' : 2*r ≤ μ) :
    d-log d-1000 ≤ log (f (π n+t) n) := by
  let Z := d-log d-1000
  let B := μ+r+1-log μ
  have hμ : 0 < μ := by linarith
  have ht₀ : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  obtain ⟨P,X,hP,hpc,hX,hprod,hxc⟩ := Critical.pool_supply_sharp
    (by omega : 0 < n) (by omega : 2 ≤ r) hp hp' (he.trans hL).le
  rw [he] at hxc
  have h₁ : (P.card:ℝ) ≤ exp B := by
    unfold B
    rw [exp_sub,exp_log hμ]
    exact hpc.trans (div_le_div_of_nonneg_left (exp_pos _).le hμ (by linarith))
  have h₂ : (P.card:ℝ)+1 ≤ 2*exp B := by
    have hh : 0 ≤ B := by
      unfold B
      linarith [log_le_sub_one_of_pos hμ,Nat.cast_nonneg (α := ℝ) r]
    linarith only [h₁,one_le_exp_iff.mpr hh]
  have h₃ : ((P.card+t:ℕ):ℝ) ≤ 2*exp (log t) := by
    have hh : B ≤ log t := by unfold B; linarith [log_nonneg (by linarith : 1 ≤ μ)]
    rw [Nat.cast_add]
    linarith only [h₁,exp_le_exp.mpr hh,exp_log ht₀]
  have hsize : P.card+t ≤ X.card := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine h₃.trans (le_trans ?_ hxc)
    rw [le_div_iff₀ (by positivity),← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_exp,log_exp]
    exact hx
  have hbudget := global_pool_budget hJ hj hd hr he hu hm hm'
  have hmoment := global_pool_moment hr hμ hxc hbudget
  have hs : 100*((P.card:ℝ)+1)*(P.card+t:ℕ)*(⌊exp Z⌋₊:ℝ)^(r-2) ≤ (X.card:ℝ)*r.factorial := by
    refine le_trans ?_ hmoment
    refine mul_le_mul ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le (exp_pos Z).le) _) (by positivity) (by positivity)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 100))
      h₃ (by positivity) (by positivity)).trans ?_
    change 100*(2*exp B)*(2*exp (log t)) ≤ (2:ℝ)^12*exp B*exp (log t)
    linarith only [mul_nonneg (exp_pos B).le (exp_pos (log t)).le]
  have hf := Critical.restricted_lower_sharp hP hX hprod hsize ht hr hs
  have hpos : 0 < (f (π n+t) n:ℝ) := Nat.cast_pos.mpr (by omega)
  apply (le_log_iff_exp_le hpos).mpr
  exact (Nat.lt_floor_add_one (exp Z)).le.trans (by exact_mod_cast hf)

end KiwiLean.P16a

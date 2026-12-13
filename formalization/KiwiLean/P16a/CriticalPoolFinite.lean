module

public import KiwiLean.P16a.CriticalPoolSupply
public import KiwiLean.P16a.CriticalPoolRandom

/-! Sufficient logarithmic inequalities for the restricted prime pool. -/

@[expose] public section
namespace KiwiLean.P16a.Critical
open Real
open scoped Nat.Prime

private lemma moment {M L r : ℕ} {a Z μ T : ℝ} (hr : 2 ≤ r)
    (hμ : 0 < μ) (hl : (L:ℝ) ≤ exp Z)
    (hM : exp ((r:ℝ)*μ) / (64*μ)^r ≤ M)
    (hs : a + T + log 8 + r*(log (64*μ)+1+Z-log r) ≤ (r:ℝ)*μ) :
    8 * exp a * exp T * (L:ℝ)^r ≤ (M:ℝ)*r.factorial := by
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : 8 * exp a * exp T * (exp Z)^r * (64*μ)^r * exp r ≤ exp ((r:ℝ)*μ) * (r:ℝ)^r := by
    rw [← log_le_log_iff (by positivity) (by positivity)]
    repeat' rw [log_mul (by positivity) (by positivity)]
    simp only [log_pow, log_exp]
    linarith only [hs]
  have hf := (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp (r:ℝ) hr'.le r)
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (64*μ)^r * exp r)).mp
  calc
    _ ≤ 8 * exp a * exp T * (exp Z)^r * (64*μ)^r * exp r := by
      rw [← mul_assoc]
      gcongr
    _ ≤ _ := hc
    _ ≤ ((M:ℝ)*(64*μ)^r)*(exp r*r.factorial) :=
      mul_le_mul ((div_le_iff₀ (by positivity)).mp hM) hf (by positivity) (by positivity)
    _ = _ := by ring

/-- Sufficient inequalities for achieving e^Z. The first loss accounts
for distinct choices of supports, the second includes local sparsity. -/
theorem finite_lower {n t r : ℕ} {Z μ T : ℝ} (hn : 0 < n) (ht : 0 < t)
    (hr : 2 ≤ r) (hμ : 512 ≤ μ) (hrμ : 2*(r:ℝ) ≤ μ) (hL : (r:ℝ)*μ ≤ log n)
    (ht' : μ+r+1 ≤ T) (htT : log t ≤ T)
    (hm : T + log 2 + r*log (64*μ) ≤ (r:ℝ)*μ)
    (hs : μ+r+1 + T + log 8 + r*(log (64*μ)+1+Z-log r) ≤ (r:ℝ)*μ) :
    exp Z ≤ f (π n+t) n := by
  obtain ⟨P,X,hP,hp,hX,hprod,hc⟩ := pool_supply hn hr hμ hrμ hL
  have hμ' : 0 < μ := by linarith
  have hpt := hp.trans (exp_le_exp.mpr ht')
  have hp₁ : (P.card:ℝ)+1 ≤ 2 * exp (μ+r+1) := by
    linarith only [hp, one_le_exp_iff.mpr (by positivity : 0 ≤ μ+r+1)]
  have hp₂ : (↑(P.card+t:ℕ):ℝ) ≤ 2 * exp T := by
    rw [Nat.cast_add]; linarith only [hpt,(log_le_iff_le_exp (Nat.cast_pos.mpr ht)).mp htT]
  have hx : P.card + t ≤ X.card := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine hp₂.trans (le_trans ?_ hc)
    rw [le_div_iff₀ (by positivity), ← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_exp, log_exp]
    linarith only [hm]
  have hsize := moment hr hμ' (Nat.floor_le (exp_pos Z).le) hc hs
  have hu : 2*((P.card:ℝ)+1)*(P.card+t:ℕ)*(⌊exp Z⌋₊:ℝ)^r ≤ (X.card:ℝ)*r.factorial := by
    refine le_trans ?_ hsize
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hp₁ (by norm_num : (0:ℝ) ≤ 2))
      hp₂ (by positivity) (by positivity)).trans_eq ?_
    ring
  have hf := restricted_lower hP hX hprod hx ht hu
  exact (Nat.lt_floor_add_one (exp Z)).le.trans (by exact_mod_cast hf)

end KiwiLean.P16a.Critical

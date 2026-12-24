module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Extracting infinitely many large discrepancies from the prefix estimates in §5. -/

@[expose] public section
namespace KiwiLean.P15c
open Filter Finset Real

variable {q d : ℕ} {D : ℕ → ℝ} {C : ℝ}

/-- The witnesses cannot stay in a finite prefix. Choose the next block so
large that the witness also has discrepancy at least one, absorbing the
rounding loss. -/
private theorem extract_prefix {f g : ℕ → ℝ} {k : ℝ} (hd : 2 ≤ d) (hC : 0 < C) (hk : 0 < k)
    (hu : ∀ B : ℝ, 1 ≤ B → ∃ m : ℕ, 1 ≤ m ∧ B < f m)
    (hcomp : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → n ≤ q^m → exp (exp 1) ≤ n →
      0 ≤ g n ∧ g n ≤ k * f m)
    (h : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ n ≤ q^m ∧ f m ^ d ≤ C * (D n + 1)) :
    ∃ᶠ n : ℕ in atTop, g n ^ d ≤ k^d * (2*C) * D n := by
  apply frequently_atTop'.mpr
  intro N
  let T := max N ⌈exp (exp 1)⌉₊
  let U := (range (T+1)).sup' (by simp) D
  obtain ⟨m, hm, hf⟩ := hu (max 1 (C * (max 1 U + 1))) (le_max_left _ _)
  have hf' : 1 ≤ f m := (le_max_left _ _).trans hf.le
  obtain ⟨n, hn, hnq, hmn⟩ := h m hm
  have hD : max 1 U < D n := by
    have hu' := ((le_max_right _ _).trans_lt hf).trans_le
      ((le_self_pow₀ hf' (show d ≠ 0 by omega)).trans hmn)
    exact lt_of_add_lt_add_right ((mul_lt_mul_iff_right₀ hC).mp hu')
  have ht : T < n := by
    by_contra! hnt
    have hnu : D n ≤ U := le_sup' D (mem_range.mpr (by omega))
    exact (hnu.trans (le_max_right _ _)).not_gt hD
  have hn' : exp (exp 1) ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    ((le_max_right _ _).trans ht.le))
  obtain ⟨hg, hgn⟩ := hcomp m n hm hn hnq hn'
  refine ⟨n, (le_max_left _ _).trans_lt ht, (pow_le_pow_left₀ hg hgn d).trans ?_⟩
  rw [mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hd' := (le_max_left _ _).trans hD.le
  exact hmn.trans (by linarith only [mul_le_mul_of_nonneg_left hd' hC.le])

private lemma prefix_log_le {m n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (hnq : n ≤ q^m) :
    log n ≤ (q : ℝ) * m := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (n : ℝ) ≤ (q : ℝ)^m := by exact_mod_cast hnq
  have hu := log_le_log hn' hle
  rw [log_pow] at hu
  linarith only [hu, mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hq')
    (Nat.cast_nonneg (α := ℝ) m), Nat.cast_nonneg (α := ℝ) m]

/-- At bounded quality, the full logarithmic power occurs infinitely often. -/
theorem prefix_rate (hq : 2 ≤ q) (hd : 2 ≤ d) (hC : 0 < C)
    (h : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ n ≤ q^m ∧ (m : ℝ)^d ≤ C * (D n + 1)) :
    ∃ᶠ n : ℕ in atTop, (log n)^d ≤ (q:ℝ)^d * (2*C) * D n := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  refine extract_prefix (f := fun m => (m : ℝ)) (g := fun n => log n)
    hd hC hq' ?_ ?_ h
  · intro B hB
    obtain ⟨m, hm⟩ := exists_nat_gt B
    exact ⟨m, Nat.one_le_cast.mp (hB.trans hm.le), hm⟩
  · exact fun _ _ _ hn hnq _ =>
      ⟨log_nonneg (Nat.one_le_cast.mpr hn), prefix_log_le hq hn hnq⟩

/-- For x ≤ Qy, use the scale factor u = √(Qy/x) ≥ 1 and log u ≤ u − 1.
This permits very short prefixes relative to the block size. -/
private lemma log_ratio {x y Q : ℝ} (hx : 0 < x) (hl : 1 ≤ log x)
    (hy : 1 ≤ y) (hQ : 1 ≤ Q) (hxy : x ≤ Q * y) :
    x / (log x)^2 ≤ 4 * Q * (y / (1 + log y)^2) := by
  let u := √(Q * y / x)
  have hy' : 0 < y := zero_lt_one.trans_le hy
  have hu : 1 ≤ u := one_le_sqrt.mpr ((le_div_iff₀ hx).mpr (by simpa using hxy))
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have he : u^2 * x = Q * y := by
    rw [show u^2 = Q * y / x from sq_sqrt (by positivity), div_mul_cancel₀ _ hx.ne']
  have hl' : log y ≤ 2 * log u + log x := by
    have := log_le_log hy' (le_mul_of_one_le_left hy'.le hQ)
    rw [← he, log_mul (by positivity) hx.ne', log_pow] at this
    norm_num at this
    exact this
  have hb : 1 + log y ≤ 2 * u * log x := by
    linarith only [hl', log_le_sub_one_of_pos hu', hl,
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  have hs := pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg hy)) hb 2
  have hx' : 0 < log x := zero_lt_one.trans_le hl
  have hy'' : 0 < 1 + log y := add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hy)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs hx.le, congrArg (· * (log x)^2) he]

private lemma log_rate_unbounded (B : ℝ) (hB : 1 ≤ B) :
    ∃ m : ℕ, 1 ≤ m ∧ B < (m : ℝ) / (1 + log m)^2 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (16 * B)
  have hk' : 1 ≤ (k : ℝ) := by linarith
  have hk₀ : 0 < (k : ℝ) := zero_lt_one.trans_le hk'
  refine ⟨k^4, Nat.one_le_pow _ _ (Nat.one_le_cast.mp hk'), ?_⟩
  rw [Nat.cast_pow, log_pow]
  norm_num
  have hl := log_nonneg hk'
  have hu : 1 + 4 * log k ≤ 4 * k := by linarith [log_le_sub_one_of_pos hk₀]
  have hs := pow_le_pow_left₀ (by positivity) hu 2
  rw [lt_div_iff₀ (by positivity)]
  have hk₂ : 16 * B < (k : ℝ)^2 := hk.trans_le (le_self_pow₀ hk' (by decide))
  linarith only [mul_lt_mul_of_pos_right hk₂ (pow_pos hk₀ 2),
    mul_le_mul_of_nonneg_left hs (zero_le_one.trans hB)]

/-- With arbitrary generating matrices the loss is a power of log log n. -/
theorem prefix_log_rate (hq : 2 ≤ q) (hd : 2 ≤ d) (hC : 0 < C)
    (h : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ n ≤ q^m ∧
      ((m : ℝ) / (1 + log m)^2)^d ≤ C * (D n + 1)) :
    ∃ᶠ n : ℕ in atTop, (log n / (log (log n))^2)^d ≤ (4*q:ℝ)^d * (2*C) * D n := by
  have hq' : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr (by omega)
  refine extract_prefix (f := fun m => (m : ℝ) / (1 + log m)^2)
    (g := fun n => log n / (log (log n))^2) (k := 4 * q)
    hd hC (by positivity) log_rate_unbounded ?_ h
  intro m n hm hn hnq he
  have hnn : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl := (le_log_iff_exp_le hnn).mpr he
  have hl' := (exp_pos _).trans_le hl
  exact ⟨div_nonneg hl'.le (sq_nonneg _), log_ratio hl' ((le_log_iff_exp_le hl').mpr hl)
    (Nat.one_le_cast.mpr hm) hq' (prefix_log_le hq hn hnq)⟩

end KiwiLean.P15c

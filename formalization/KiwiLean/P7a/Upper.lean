import KiwiLean.P7a.Cover

/-! Numerical choices for the two fixed-deficit rectangle constructions. -/

namespace KiwiLean.P7a
open Filter

private lemma eventually_large (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ (n : ℝ) := by
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
  exact (Nat.le_ceil x).trans (Nat.cast_le.mpr hn)

private lemma eventually_shift {q l : ℝ} (hq : 0 < q) (hl : 0 ≤ l) :
    ∀ᶠ n : ℕ in atTop, 32 * (l * Real.sqrt n) ≤ q * n := by
  filter_upwards [eventually_large (1024 * l ^ 2 / q ^ 2)] with n hn
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  have he := (div_le_iff₀ (by positivity : 0 < q ^ 2)).mp hn
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) n)]

/-- The imbalance differs from the intended shift by between r and r+1.
This pays for the smaller rectangles even at equality in the budget. -/
private lemma edge_budget {a b d n r q t : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ t)
    (hq : q ≤ 1 / 3) (hab : b = n - r - a)
    (ha₀ : (n - r) / 2 + t - r < a + 1) (ha₁ : a ≤ (n - r) / 2 + t - r)
    (hd : q * (n / 2 - t) + 4 * r ≤ d) :
    n ^ 2 / 4 - (r * (1 / 2 - q) * n + t ^ 2) < a * b + 2 * r * d := by
  let e := (n - r) / 2 + t - a
  have her : r ≤ e := by dsimp [e]; linarith
  have he : e ≤ 2 * r := by dsimp [e]; linarith
  have hesq : e ^ 2 ≤ 4 * r ^ 2 := by
    have := (sq_le_sq₀ (by linarith : 0 ≤ e) (by linarith : 0 ≤ 2 * r)).mpr he
    linarith
  have heq : r * q ≤ e := by
    linarith only [her, hr, mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ r)]
  have heab : a * b = (n - r) ^ 2 / 4 - (t - e) ^ 2 := by
    rw [hab]
    dsimp [e]
    ring
  rw [heab]
  linarith only [hesq, mul_le_mul_of_nonneg_right heq ht,
    mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ r), pow_pos (by linarith : 0 < r) 2]

private lemma eventually_sizes {q l : ℝ} {r : ℕ} (hr : 0 < r)
    (hq : 0 < q) (hq' : q ≤ 1 / 3) (hl : 0 ≤ l) :
    ∀ᶠ n : ℕ in atTop, ∃ a b d : ℕ,
      a + b + r = n ∧ d ≤ a ∧ d ≤ b ∧ r ≤ d ∧
      (a : ℝ) ≤ b + 2 * (l * Real.sqrt n) ∧
      2 * (l * Real.sqrt n) ≤ (d : ℝ) ∧ q * b + r ≤ (d : ℝ) ∧
      (d : ℝ) ≤ q * (n / 2 - l * Real.sqrt n) + 4 * r + 1 ∧
      (n : ℝ) ^ 2 / 4 - ((r : ℝ) * (1 / 2 - q) + l ^ 2) * n <
        (a : ℝ) * b + 2 * r * d := by
  filter_upwards [eventually_shift hq hl, eventually_large (100 * r / q)] with n ht hn
  let t := l * Real.sqrt n
  let a := ⌊((n : ℝ) - r) / 2 + t - r⌋₊
  let b := n - r - a
  let d := ⌈q * ((n : ℝ) / 2 - t) + 4 * r⌉₊
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have ht₀ : 0 ≤ t := by unfold t; positivity
  change 32 * t ≤ q * n at ht
  have hn₀ := (div_le_iff₀ hq).mp hn
  have hn₁ := mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg (α := ℝ) n)
  have ha₀ : ((n : ℝ) - r) / 2 + t - r < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have ha₁ : (a : ℝ) ≤ ((n : ℝ) - r) / 2 + t - r := Nat.floor_le (by linarith)
  have har : a + r ≤ n := by
    have : (a : ℝ) + r ≤ n := by linarith
    exact_mod_cast this
  have hab : (b : ℝ) = n - (r : ℝ) - a := by
    dsimp [b]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hqt := mul_le_mul_of_nonneg_right hq' ht₀
  have hd₀ : q * ((n : ℝ) / 2 - t) + 4 * r ≤ (d : ℝ) := Nat.le_ceil _
  have hd₁ : (d : ℝ) < q * ((n : ℝ) / 2 - t) + 4 * r + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hda : (d : ℝ) ≤ a := by linarith [mul_nonneg hq.le ht₀]
  have hdb : (d : ℝ) ≤ b := by linarith [mul_nonneg hq.le ht₀]
  have hdr : (r : ℝ) ≤ d := by linarith
  refine ⟨a, b, d, by dsimp [b]; omega, Nat.cast_le.mp hda, Nat.cast_le.mp hdb,
    Nat.cast_le.mp hdr, by linarith, by linarith, ?_, hd₁.le, ?_⟩
  · have hb : (b : ℝ) ≤ (n : ℝ) / 2 - t + 2 * r := by linarith
    linarith only [mul_le_mul_of_nonneg_left hb hq.le, hd₀,
      mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg (α := ℝ) r), hr']
  · have hm := edge_budget hr' ht₀ hq' hab ha₀ ha₁ hd₀
    dsimp [t] at hm
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hm
    linarith only [hm]

private lemma cyclic_size {b j r d : ℕ} {q : ℝ} (hr : 0 < r)
    (hq' : q ≤ 1 / 3) (hrq : (j : ℝ) ≤ r * q) (hb : q * b + r ≤ (d : ℝ)) :
    ∃ s : ℕ, b ≤ r * s ∧ j * s ≤ d := by
  let s := ⌈(b : ℝ) / r⌉₊
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hbs : (b : ℝ) ≤ (s : ℝ) * r := (div_le_iff₀ hr').mp (Nat.le_ceil _)
  have hs : (s : ℝ) < (b : ℝ) / r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hjr : (j : ℝ) ≤ r := by
    linarith [mul_le_mul_of_nonneg_left hq' hr'.le]
  have hbj : (j : ℝ) * ((b : ℝ) / r) ≤ q * b := by
    rw [← mul_div_assoc, div_le_iff₀ hr']
    linarith only [mul_le_mul_of_nonneg_right hrq (Nat.cast_nonneg (α := ℝ) b)]
  have hjs : (j : ℝ) * s ≤ d := by
    linarith only [mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg (α := ℝ) j), hbj, hjr, hb]
  rw [mul_comm] at hbs
  exact ⟨s, by exact_mod_cast hbs, by exact_mod_cast hjs⟩

private lemma enlarge_book {n : ℕ} {m b b' : ℝ} (h : Attains n m b) (hb : b ≤ b') :
    Attains n m b' := by
  obtain ⟨W, F, D, G, E, hW, hG, hm, hB⟩ := h
  exact ⟨W, F, D, G, E, hW, hG, hm, fun x y hxy => (hB x y hxy).trans hb⟩

/-- A feasible choice of r and j gives the linear upper bound, including when
the allowed deficit is exactly r times (1/2 − q). -/
theorem upper_linear {c q : ℝ} {r j : ℕ}
    (hq : 0 < q) (hq' : q ≤ 1 / 3) (hr : 0 < r) (hj : 0 < j)
    (hjq : 1 ≤ (j : ℝ) * q) (hrq : (j : ℝ) ≤ r * q) (hc : (r : ℝ) * (1 / 2 - q) ≤ c) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Attains n ((n : ℝ) ^ 2 / 4 - c * n) (q * n / 2 + C) := by
  refine ⟨4 * r + 1, ?_⟩
  filter_upwards [eventually_sizes hr hq hq' (le_refl (0 : ℝ))] with n hn
  obtain ⟨a, b, d, he, hda, hdb, hdr, hab, _, hbd, hu, hm⟩ := hn
  norm_num at hab hu hm
  have hab' : a ≤ b := by exact_mod_cast hab
  have hd := hr.trans_le hdr
  have hm' : (n : ℝ) ^ 2 / 4 - c * n < (a : ℝ) * b + 2 * r * d := by
    linarith only [hm, mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n)]
  have h : Attains (a + b + r) ((n : ℝ) ^ 2 / 4 - c * n) (max (r : ℝ) d) := by
    rcases le_total r (j * j) with hrj | hjr
    · obtain ⟨s, hbs, hsd⟩ := cyclic_size hr hq' hrq hbd
      exact attains_cyclic hj hr hrj (hab'.trans hbs) hbs hsd hsd hda hdb hd hm'
    · have hbj : (b : ℝ) ≤ (j : ℝ) * d := by
        have hqb : q * b ≤ (d : ℝ) := by linarith
        linarith only [mul_le_mul_of_nonneg_left hqb (Nat.cast_nonneg (α := ℝ) j),
          mul_le_mul_of_nonneg_right hjq (Nat.cast_nonneg (α := ℝ) b)]
      have hbj' : b ≤ j * d := by exact_mod_cast hbj
      exact attains_grid hj hj hjr (hab'.trans hbj') hbj' hda hdb hd hm'
  rw [he, max_eq_right (Nat.cast_le.mpr hdr)] at h
  exact enlarge_book h (by linarith only [hu])

/-- With positive slack, an asymmetric (k+1)-by-k grid realizes the
square-root improvement. -/
theorem upper_sqrt {c : ℝ} {k : ℕ} (hk : 3 ≤ k)
    (hc : 0 < c - (k : ℝ) * (k + 1) * (1 / 2 - 1 / k)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Attains n ((n : ℝ) ^ 2 / 4 - c * n)
        ((n : ℝ) / (2 * k) -
          Real.sqrt (c - (k : ℝ) * (k + 1) * (1 / 2 - 1 / k)) / k * Real.sqrt n + C) := by
  let r := (k + 1) * k
  let l := Real.sqrt (c - (k : ℝ) * (k + 1) * (1 / 2 - 1 / k))
  have hk₀ : 0 < k := by omega
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₁ : 0 < (k : ℝ) := by positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hq : (0 : ℝ) < 1 / k := by positivity
  have hq' : (1 : ℝ) / k ≤ 1 / 3 := by
    rw [div_le_iff₀ hk₁]
    linarith
  have hec : (r : ℝ) * (1 / 2 - 1 / k) + l ^ 2 = c := by
    dsimp [l, r]
    rw [Real.sq_sqrt hc.le]
    push_cast
    ring
  refine ⟨4 * r + 1, ?_⟩
  filter_upwards [eventually_sizes hr hq hq' (Real.sqrt_nonneg (c -
      (k : ℝ) * (k + 1) * (1 / 2 - 1 / k)))] with n hn
  obtain ⟨a, b, d, he, hda, hdb, hdr, hab, htd, hbd, hu, hm⟩ := hn
  rw [hec] at hm
  have hbk : (b : ℝ) ≤ (k : ℝ) * d := by
    have h : (b : ℝ) / k ≤ (d : ℝ) := by
      rw [div_eq_mul_one_div, mul_comm]
      linarith only [hbd, Nat.cast_nonneg (α := ℝ) r]
    linarith only [(div_le_iff₀ hk₁).mp h]
  have hak : (a : ℝ) ≤ ((k : ℝ) + 1) * d := by linarith only [hab, htd, hbk]
  have h := attains_grid (Nat.succ_pos k) hk₀ (le_refl r)
    (by exact_mod_cast hak : a ≤ (k + 1) * d) (by exact_mod_cast hbk : b ≤ k * d)
    hda hdb (hr.trans_le hdr) hm
  rw [he, max_eq_right (Nat.cast_le.mpr hdr)] at h
  apply enlarge_book h
  convert hu using 1
  ring

end KiwiLean.P7a

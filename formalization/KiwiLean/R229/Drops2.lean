import KiwiLean.R229.LogConcave
import Mathlib.Tactic

/-!
# R229: adjacent log-concavity of the truncated drops

The truncated drops of `cons a R` are the interval sums `F (D R) (lo a R k) k` of the drops of `R`
(equation (1)).  In the sliding regime `2k ≥ n_R + 2a` the interval is `[k-a, k]`, and the second
interval comparison bounds its neighbouring sums; in the expanding regime `n_R + 2a ≥ 2k` the interval is
`[n_R+a-k, k]`, and the first interval comparison does the same.  Below the support everything vanishes.
This proves the adjacent form of log-concavity by induction on the number of coordinates.
-/

set_option maxHeartbeats 1000000

namespace KiwiLean.R229
open Finset

variable {r : ℕ}

/-- Equation (1) as an interval sum of the drops of the tail. -/
theorem D_cons_F (a : ℕ) (R : Fin r → ℕ) (m : ℤ) :
    D (Fin.cons a R) m = F (fun s => D R s) (lo a R m) m :=
  D_cons_Icc a R m

/-- In dimension zero the truncated drops are the unit mass at zero. -/
theorem D_zero_dim (V : Fin 0 → ℕ) (k : ℤ) : D V k = if k = 0 then 1 else 0 := by
  have hn := nint_nonneg V
  by_cases hk : 2 * k ≥ nint V
  · rw [D_eq_rdrop hk, rdrop, p_zero_dim, p_zero_dim]
    by_cases h0 : k = 0
    · subst h0
      simp
    · have h1 : ¬ (k + 1 = 0) := by omega
      simp [h0, h1]
  · rw [D_nonpos_below hk]
    have hn0 : nint V = 0 := by simp [nint, deg]
    have hk' : 2 * k < nint V := not_le.mp hk
    have h0 : ¬ (k = 0) := by omega
    simp [h0]

/-- **One-coordinate step of log-concavity**: if the drops of `R` are nonnegative and log-concave, so are
the adjacent drops of `cons a R`. -/
theorem D_adjacent_cons (a : ℕ) (R : Fin r → ℕ) (k : ℤ)
    (hf : ∀ s, 0 ≤ D R s)
    (hlc : ∀ x y : ℤ, x ≤ y → D R (x - 1) * D R y ≤ D R x * D R (y - 1)) :
    D (Fin.cons a R) (k - 1) * D (Fin.cons a R) (k + 1) ≤ D (Fin.cons a R) k * D (Fin.cons a R) k := by
  by_cases hk : 2 * k < nint (Fin.cons a R)
  · have hD : D (Fin.cons a R) k = 0 := D_nonpos_below (by omega)
    have hD1 : D (Fin.cons a R) (k - 1) = 0 := D_nonpos_below (by omega)
    rw [hD, hD1, zero_mul, zero_mul]
  by_cases hk2 : nint (Fin.cons a R) + (a : ℤ) ≤ 2 * k
  · have hlo : lo a R k = k - (a : ℤ) := by
      rw [lo, nint_cons] at *
      exact max_eq_left (by omega)
    have hDk : D (Fin.cons a R) k = F (fun s => D R s) (k - (a : ℤ)) k := by
      rw [D_cons_F, hlo]
    have hD1 : D (Fin.cons a R) (k - 1) ≤ F (fun s => D R s) (k - (a : ℤ) - 1) (k - 1) := by
      rw [D_cons_F]
      refine F_le hf ?_ (le_refl _)
      have hmax : k - 1 - (a : ℤ) ≤ lo a R (k - 1) := le_max_left _ _
      exact le_trans (le_of_eq (by ring : k - (a : ℤ) - 1 = k - 1 - (a : ℤ))) hmax
    have hD2 : D (Fin.cons a R) (k + 1) ≤ F (fun s => D R s) (k - (a : ℤ) + 1) (k + 1) := by
      rw [D_cons_F]
      refine F_le hf ?_ (le_refl _)
      have hmax : k + 1 - (a : ℤ) ≤ lo a R (k + 1) := le_max_left _ _
      exact le_trans (le_of_eq (by ring : k - (a : ℤ) + 1 = k + 1 - (a : ℤ))) hmax
    have hS2 := F_mul_S2 hf hlc (i := k - (a : ℤ)) (j := k) (by omega)
    have hgoal : F (fun s => D R s) (k - (a : ℤ) - 1) (k - 1)
        * F (fun s => D R s) (k - (a : ℤ) + 1) (k + 1)
        ≤ F (fun s => D R s) (k - (a : ℤ)) k * F (fun s => D R s) (k - (a : ℤ)) k := by
      exact hS2
    calc D (Fin.cons a R) (k - 1) * D (Fin.cons a R) (k + 1)
        ≤ F (fun s => D R s) (k - (a : ℤ) - 1) (k - 1)
          * F (fun s => D R s) (k - (a : ℤ) + 1) (k + 1) :=
          mul_le_mul hD1 hD2 (D_nonneg (r + 1) (Fin.cons a R) _) (F_nonneg hf _ _)
      _ ≤ F (fun s => D R s) (k - (a : ℤ)) k * F (fun s => D R s) (k - (a : ℤ)) k := hgoal
      _ = D (Fin.cons a R) k * D (Fin.cons a R) k := by rw [hDk]
  · have hlo : lo a R k = nint (Fin.cons a R) - k := by
      rw [lo, nint_cons] at *
      exact max_eq_right (by omega)
    have hDk : D (Fin.cons a R) k = F (fun s => D R s) (nint (Fin.cons a R) - k) k := by
      rw [D_cons_F, hlo]
    have hD1 : D (Fin.cons a R) (k - 1)
        ≤ F (fun s => D R s) (nint (Fin.cons a R) - k + 1) (k - 1) := by
      rw [D_cons_F]
      refine F_le hf ?_ (by omega)
      have hmax : nint (Fin.cons a R) - (k - 1) ≤ lo a R (k - 1) := le_max_right _ _
      exact le_trans (by ring_nf; omega) hmax
    have hD2 : D (Fin.cons a R) (k + 1)
        ≤ F (fun s => D R s) (nint (Fin.cons a R) - k - 1) (k + 1) := by
      rw [D_cons_F]
      refine F_le hf ?_ (by omega)
      have hmax : nint (Fin.cons a R) - (k + 1) ≤ lo a R (k + 1) := le_max_right _ _
      exact le_trans (by ring_nf; omega) hmax
    have hS1 := F_mul_S1 hf hlc (i := nint (Fin.cons a R) - k) (j := k)
    have hgoal : F (fun s => D R s) (nint (Fin.cons a R) - k + 1) (k - 1)
        * F (fun s => D R s) (nint (Fin.cons a R) - k - 1) (k + 1)
        ≤ F (fun s => D R s) (nint (Fin.cons a R) - k) k
          * F (fun s => D R s) (nint (Fin.cons a R) - k) k := by
      exact hS1
    calc D (Fin.cons a R) (k - 1) * D (Fin.cons a R) (k + 1)
        ≤ F (fun s => D R s) (nint (Fin.cons a R) - k + 1) (k - 1)
          * F (fun s => D R s) (nint (Fin.cons a R) - k - 1) (k + 1) :=
          mul_le_mul hD1 hD2 (D_nonneg (r + 1) (Fin.cons a R) _) (F_nonneg hf _ _)
      _ ≤ F (fun s => D R s) (nint (Fin.cons a R) - k) k
            * F (fun s => D R s) (nint (Fin.cons a R) - k) k := hgoal
      _ = D (Fin.cons a R) k * D (Fin.cons a R) k := by rw [hDk]


/-- **The sliding regime of Lemma 4 (4).**  For the one-coordinate pair `C = cons a R ≤ A = cons (a+1) R`,
above the middle degree of `A` the ratio `D_C m / D_A m` does not increase: this is the manuscript's
case `2k ≥ n_R + 2a + 2`, where the window of `D_A` slides up by one and `F_mul_shift_Icc` gives the
comparison. -/
theorem D_ratio_sliding (a : ℕ) (R : Fin r → ℕ) {k : ℤ}
    (hlc : ∀ x y : ℤ, x ≤ y → D R (x - 1) * D R y ≤ D R x * D R (y - 1))
    (hk : nint R + 2 * (a : ℤ) + 2 ≤ 2 * k) :
    D (Fin.cons a R) (k + 1) * D (Fin.cons (a + 1) R) k
      ≤ D (Fin.cons a R) k * D (Fin.cons (a + 1) R) (k + 1) := by
  set f := fun s => D R s with hf_def
  have hClo : ∀ m : ℤ, nint R + 2 * (a : ℤ) ≤ 2 * m →
      D (Fin.cons a R) m = F f (m - (a : ℤ)) m := by
    intro m hm
    rw [D_cons_F, lo, nint_cons, max_eq_left (by omega)]
  have hAlo : ∀ m : ℤ, nint R + 2 * (a : ℤ) + 2 ≤ 2 * m →
      D (Fin.cons (a + 1) R) m = F f (m - (a : ℤ) - 1) m := by
    intro m hm
    have e : m - (((a + 1 : ℕ)) : ℤ) = m - (a : ℤ) - 1 := by push_cast; ring
    rw [D_cons_F, lo, nint_cons, e, max_eq_left (by omega)]
  have hk' : nint R + 2 * (a : ℤ) ≤ 2 * (k + 1) := by omega
  rw [hClo (k + 1) hk', hClo k (by omega), hAlo k hk, hAlo (k + 1) (by omega)]
  have key := F_mul_shift_Icc (f := f) (hlc := hlc)
    (i := k - (a : ℤ) - 1) (j := k) (by omega)
  have d1 : F f (k - (a : ℤ)) k = F f (k - (a : ℤ) - 1) k - f (k - (a : ℤ) - 1) := by
    have h := F_bot_gen (f := f) (i := k - (a : ℤ) - 1) (j := k) (by omega)
    rw [show k - (a : ℤ) - 1 + 1 = k - (a : ℤ) from by ring] at h
    linarith
  have d2 : F f (k - (a : ℤ)) (k + 1) = F f (k - (a : ℤ)) k + f (k + 1) := by
    have h := F_top_gen (f := f) (i := k - (a : ℤ)) (j := k + 1) (by omega)
    rwa [show k + 1 - 1 = k from by ring] at h
  have d3 : F f (k - (a : ℤ) - 1 + 2) (k + 1) = F f (k - (a : ℤ)) (k + 1) - f (k - (a : ℤ)) := by
    have h := F_bot_gen (f := f) (i := k - (a : ℤ)) (j := k + 1) (by omega)
    have e : k - (a : ℤ) + 1 = k - (a : ℤ) - 1 + 2 := by ring
    rw [e] at h
    linarith
  have e3 : k + 1 - (a : ℤ) = k - (a : ℤ) - 1 + 2 := by ring
  have e4 : k + 1 - (a : ℤ) - 1 = k - (a : ℤ) := by ring
  rw [show k - (a : ℤ) - 1 + 1 = k - (a : ℤ) from by ring] at key
  rw [e4, e3, d3, d1]
  linarith [key]


/-- **The expanding regime of Lemma 4 (4).**  For the one-coordinate pair `C = cons a R ≤ A = cons (a+1) R`,
below the middle degree of `C` the ratio `D_C m / D_A m` does not increase: this is the manuscript's case
`2k ≤ n_R + 2a`, where the window grows at both ends and `F_mul_left2` gives the comparison.  Below the
support of `D_A` both sides vanish. -/
theorem D_ratio_expanding (a : ℕ) (R : Fin r → ℕ) {k : ℤ}
    (hf : ∀ s, 0 ≤ D R s)
    (hlc : ∀ x y : ℤ, x ≤ y → D R (x - 1) * D R y ≤ D R x * D R (y - 1))
    (hk : 2 * (k + 1) ≤ nint R + 2 * (a : ℤ)) :
    D (Fin.cons a R) (k + 1) * D (Fin.cons (a + 1) R) k
      ≤ D (Fin.cons a R) k * D (Fin.cons (a + 1) R) (k + 1) := by
  set f := fun s => D R s with hf_def
  have hClo : ∀ m : ℤ, 2 * m ≤ nint R + 2 * (a : ℤ) →
      D (Fin.cons a R) m = F f (nint R + (a : ℤ) - m) m := by
    intro m hm
    rw [D_cons_F, lo, nint_cons, max_eq_right (by omega), ← hf_def]
  have hAlo : ∀ m : ℤ, 2 * m ≤ nint R + 2 * (a : ℤ) + 2 →
      D (Fin.cons (a + 1) R) m = F f (nint R + (a : ℤ) + 1 - m) m := by
    intro m hm
    have e : m - (((a + 1 : ℕ)) : ℤ) = m - (a : ℤ) - 1 := by push_cast; ring
    rw [D_cons_F, lo, nint_cons, e,
      max_eq_right (show m - (a : ℤ) - 1 ≤ nint R + (((a + 1 : ℕ)) : ℤ) - m by omega), ← hf_def]
    exact congrArg (fun t => F f t m) (by push_cast; ring)
  have hDk : D (Fin.cons (a + 1) R) k = F f (nint R + (a : ℤ) + 1 - k) k := hAlo k (by omega)
  rcases lt_or_ge (2 * k) (nint R + (a : ℤ) + 1) with hcase | hcase
  · have hz : D (Fin.cons (a + 1) R) k = 0 := by
      rw [hDk]
      exact F_empty (by omega)
    rw [hz, mul_zero]
    exact mul_nonneg (D_nonneg (r + 1) _ _) (D_nonneg (r + 1) _ _)

  · have hk0 : 2 * k ≤ nint R + 2 * (a : ℤ) := by omega
    have e1 : nint R + (a : ℤ) + 1 - (k + 1) = nint R + (a : ℤ) - k := by ring
    have e2 : nint R + (a : ℤ) - (k + 1) = nint R + (a : ℤ) - k - 1 := by ring
    have e3 : nint R + (a : ℤ) + 1 - k = nint R + (a : ℤ) - k + 1 := by ring
    rw [hClo (k + 1) hk, hClo k hk0, hDk, hAlo (k + 1) (by omega), e1, e2, e3]
    have hle : nint R + (a : ℤ) - k ≤ k := by omega
    have key := F_mul_left2 (f := f) hf hlc (nint R + (a : ℤ) - k) k
    have d1 : F f (nint R + (a : ℤ) - k - 1) (k + 1)
        = f (nint R + (a : ℤ) - k - 1) + F f (nint R + (a : ℤ) - k) (k + 1) := by
      have h := F_bot_gen (f := f) (i := nint R + (a : ℤ) - k - 1) (j := k + 1) (by omega)
      rwa [show nint R + (a : ℤ) - k - 1 + 1 = nint R + (a : ℤ) - k from by ring] at h
    have d2 : F f (nint R + (a : ℤ) - k + 1) k
        = F f (nint R + (a : ℤ) - k) k - f (nint R + (a : ℤ) - k) := by
      have h := F_bot_gen (f := f) (i := nint R + (a : ℤ) - k) (j := k) hle
      linarith
    have d3 : F f (nint R + (a : ℤ) - k) (k + 1)
        = F f (nint R + (a : ℤ) - k) k + f (k + 1) := by
      have h := F_top_gen (f := f) (i := nint R + (a : ℤ) - k) (j := k + 1) (by omega)
      rwa [show k + 1 - 1 = k from by ring] at h
    rw [d2] at key
    rw [d1, d2]
    linarith [key]

/-- **Equation (1) in the sliding regime.**  Above the middle degree the drop of `cons a R` is the segment
of length `a+1` ending at the degree. -/
theorem D_cons_lo_sliding (a : ℕ) (R : Fin r → ℕ) {m : ℤ} (hm : nint R + 2 * (a : ℤ) ≤ 2 * m) :
    D (Fin.cons a R) m = F (fun s => D R s) (m - (a : ℤ)) m := by
  rw [D_cons_F, lo, nint_cons, max_eq_left (by omega)]

/-- **Equation (1) in the sliding regime**, for the next coordinate `a+1`. -/
theorem D_cons_lo_sliding_succ (a : ℕ) (R : Fin r → ℕ) {m : ℤ}
    (hm : nint R + 2 * (a : ℤ) + 2 ≤ 2 * m) :
    D (Fin.cons (a + 1) R) m = F (fun s => D R s) (m - (a : ℤ) - 1) m := by
  have e : m - (((a + 1 : ℕ)) : ℤ) = m - (a : ℤ) - 1 := by push_cast; ring
  rw [D_cons_F, lo, nint_cons, e,
    max_eq_left (show nint R + (((a + 1 : ℕ)) : ℤ) - m ≤ m - (a : ℤ) - 1 by omega)]

/-- **Equation (1) in the expanding regime.**  Below the middle degree the drop of `cons a R` is the
segment starting at the reflected degree `n_R + a - m`. -/
theorem D_cons_lo_expanding (a : ℕ) (R : Fin r → ℕ) {m : ℤ} (hm : 2 * m ≤ nint R + 2 * (a : ℤ)) :
    D (Fin.cons a R) m = F (fun s => D R s) (nint R + (a : ℤ) - m) m := by
  rw [D_cons_F, lo, nint_cons, max_eq_right (by omega)]

/-- **Equation (1) in the expanding regime**, for the next coordinate `a+1`. -/
theorem D_cons_lo_expanding_succ (a : ℕ) (R : Fin r → ℕ) {m : ℤ}
    (hm : 2 * m ≤ nint R + 2 * (a : ℤ) + 2) :
    D (Fin.cons (a + 1) R) m = F (fun s => D R s) (nint R + (a : ℤ) + 1 - m) m := by
  have e : m - (((a + 1 : ℕ)) : ℤ) = m - (a : ℤ) - 1 := by push_cast; ring
  rw [D_cons_F, lo, nint_cons, e,
    max_eq_right (show m - (a : ℤ) - 1 ≤ nint R + (((a + 1 : ℕ)) : ℤ) - m by omega)]
  exact congrArg (fun t => F (fun s => D R s) t m) (by push_cast; ring)


/-- lower transition -/
theorem D_ratio_transition_lo (a : ℕ) (R : Fin r → ℕ) {k : ℤ}
    (hf : ∀ s, 0 ≤ D R s) (hk : 2 * k = nint R + 2 * (a : ℤ) - 1) :
    D (Fin.cons a R) (k + 1) * D (Fin.cons (a + 1) R) k
      ≤ D (Fin.cons a R) k * D (Fin.cons (a + 1) R) (k + 1) := by
  have eC : k + 1 - (a : ℤ) = nint R + (a : ℤ) - k := by omega
  have eA : nint R + (a : ℤ) + 1 - (k + 1) = nint R + (a : ℤ) - k := by ring
  have eA2 : nint R + (a : ℤ) + 1 - k = nint R + (a : ℤ) - k + 1 := by ring
  rw [D_cons_lo_expanding (a := a) (R := R) (m := k) (by omega),
    D_cons_lo_expanding_succ (a := a) (R := R) (m := k) (by omega),
    D_cons_lo_sliding (a := a) (R := R) (m := k + 1) (by omega), eC,
    D_cons_lo_expanding_succ (a := a) (R := R) (m := k + 1) (by omega), eA, eA2]
  have hle := F_le (f := fun s => D R s) hf (a := nint R + (a : ℤ) - k + 1)
    (a' := nint R + (a : ℤ) - k) (b := k) (b' := k) (by omega) (le_refl _)
  have hnn : 0 ≤ F (fun s => D R s) (nint R + (a : ℤ) - k) (k + 1) := F_nonneg hf _ _
  calc F (fun s => D R s) (nint R + (a : ℤ) - k) (k + 1)
        * F (fun s => D R s) (nint R + (a : ℤ) - k + 1) k
      = F (fun s => D R s) (nint R + (a : ℤ) - k + 1) k
        * F (fun s => D R s) (nint R + (a : ℤ) - k) (k + 1) := mul_comm _ _
    _ ≤ F (fun s => D R s) (nint R + (a : ℤ) - k) k
        * F (fun s => D R s) (nint R + (a : ℤ) - k) (k + 1) :=
        mul_le_mul_of_nonneg_right hle hnn

/-- mid transition -/
theorem D_ratio_transition_mid (a : ℕ) (R : Fin r → ℕ) {k : ℤ}
    (hf : ∀ s, 0 ≤ D R s) (hk : 2 * k = nint R + 2 * (a : ℤ)) :
    D (Fin.cons a R) (k + 1) * D (Fin.cons (a + 1) R) k
      ≤ D (Fin.cons a R) k * D (Fin.cons (a + 1) R) (k + 1) := by
  have eC : k + 1 - (a : ℤ) = k - (a : ℤ) + 1 := by ring
  have eA : nint R + (a : ℤ) + 1 - k = k - (a : ℤ) + 1 := by omega
  have eA2 : k + 1 - (a : ℤ) - 1 = k - (a : ℤ) := by ring
  rw [D_cons_lo_sliding (a := a) (R := R) (m := k) (by omega),
    D_cons_lo_expanding_succ (a := a) (R := R) (m := k) (by omega), eA,
    D_cons_lo_sliding (a := a) (R := R) (m := k + 1) (by omega), eC,
    D_cons_lo_sliding_succ (a := a) (R := R) (m := k + 1) (by omega), eA2]
  have hle : k - (a : ℤ) ≤ k := by omega
  have d1 : F (fun s => D R s) (k - (a : ℤ)) k
      = D R (k - (a : ℤ)) + F (fun s => D R s) (k - (a : ℤ) + 1) k :=
    F_bot_gen (f := fun s => D R s) hle
  have d2 : F (fun s => D R s) (k - (a : ℤ)) (k + 1)
      = F (fun s => D R s) (k - (a : ℤ)) k + D R (k + 1) := by
    have h := F_top_gen (f := fun s => D R s) (i := k - (a : ℤ)) (j := k + 1) (by omega)
    rwa [show k + 1 - 1 = k from by ring] at h
  have d3 : F (fun s => D R s) (k - (a : ℤ) + 1) (k + 1)
      = F (fun s => D R s) (k - (a : ℤ) + 1) k + D R (k + 1) := by
    have h := F_top_gen (f := fun s => D R s) (i := k - (a : ℤ) + 1) (j := k + 1) (by omega)
    rwa [show k + 1 - 1 = k from by ring] at h
  have hnn1 : 0 ≤ D R (k - (a : ℤ)) := hf _
  have hnn2 : 0 ≤ D R (k + 1) := hf _
  have hnn3 : 0 ≤ F (fun s => D R s) (k - (a : ℤ) + 1) k := F_nonneg hf _ _
  rw [d1, d2, d3]
  nlinarith [hnn1, hnn2, hnn3]

/-- upper transition -/
theorem D_ratio_transition_hi (a : ℕ) (R : Fin r → ℕ) {k : ℤ}
    (hf : ∀ s, 0 ≤ D R s) (hk : 2 * k = nint R + 2 * (a : ℤ) + 1) :
    D (Fin.cons a R) (k + 1) * D (Fin.cons (a + 1) R) k
      ≤ D (Fin.cons a R) k * D (Fin.cons (a + 1) R) (k + 1) := by
  have eC : k + 1 - (a : ℤ) = k - (a : ℤ) + 1 := by ring
  have eA : nint R + (a : ℤ) + 1 - k = k - (a : ℤ) := by omega
  have eA2 : k + 1 - (a : ℤ) - 1 = k - (a : ℤ) := by ring
  rw [D_cons_lo_sliding (a := a) (R := R) (m := k) (by omega),
    D_cons_lo_expanding_succ (a := a) (R := R) (m := k) (by omega), eA,
    D_cons_lo_sliding (a := a) (R := R) (m := k + 1) (by omega), eC,
    D_cons_lo_sliding_succ (a := a) (R := R) (m := k + 1) (by omega), eA2]
  have hle := F_le (f := fun s => D R s) hf (a := k - (a : ℤ) + 1) (a' := k - (a : ℤ))
    (b := k + 1) (b' := k + 1) (by omega) (le_refl _)
  have hnn : 0 ≤ F (fun s => D R s) (k - (a : ℤ)) k := F_nonneg hf _ _
  calc F (fun s => D R s) (k - (a : ℤ) + 1) (k + 1) * F (fun s => D R s) (k - (a : ℤ)) k
      = F (fun s => D R s) (k - (a : ℤ)) k * F (fun s => D R s) (k - (a : ℤ) + 1) (k + 1) :=
        mul_comm _ _
    _ ≤ F (fun s => D R s) (k - (a : ℤ)) k * F (fun s => D R s) (k - (a : ℤ)) (k + 1) :=
        mul_le_mul_of_nonneg_left hle hnn



/-- **Lemma 4 (4) for a single-coordinate step, all regimes.**  For `C = cons a R ≤ A = cons (a+1) R` the
ratio `D_C m / D_A m` does not increase across adjacent degrees: the three regimes of the manuscript are
`D_ratio_sliding`, `D_ratio_expanding` and the three transition values `2k ∈ {n_R+2a-1, n_R+2a, n_R+2a+1}`. -/
theorem D_ratio_cons (a : ℕ) (R : Fin r → ℕ) (k : ℤ)
    (hf : ∀ s, 0 ≤ D R s)
    (hlc : ∀ x y : ℤ, x ≤ y → D R (x - 1) * D R y ≤ D R x * D R (y - 1)) :
    D (Fin.cons a R) (k + 1) * D (Fin.cons (a + 1) R) k
      ≤ D (Fin.cons a R) k * D (Fin.cons (a + 1) R) (k + 1) := by
  rcases lt_or_ge (2 * k) (nint R + 2 * (a : ℤ) + 2) with h1 | h1
  · rcases lt_or_ge (nint R + 2 * (a : ℤ) - 2) (2 * k) with h2 | h2
    · rcases lt_or_ge (2 * k) (nint R + 2 * (a : ℤ)) with h3 | h3
      · exact D_ratio_transition_lo a R hf (by omega)
      · rcases lt_or_ge (2 * k) (nint R + 2 * (a : ℤ) + 1) with h4 | h4
        · exact D_ratio_transition_mid a R hf (by omega)
        · exact D_ratio_transition_hi a R hf (by omega)
    · exact D_ratio_expanding a R hf hlc (by omega)
  · exact D_ratio_sliding a R hlc (by omega)


/-! ### Axiom audit -/

#print axioms KiwiLean.R229.D_zero_dim
#print axioms KiwiLean.R229.D_adjacent_cons
#print axioms KiwiLean.R229.D_ratio_sliding
#print axioms KiwiLean.R229.D_ratio_expanding
#print axioms KiwiLean.R229.D_cons_lo_sliding
#print axioms KiwiLean.R229.D_cons_lo_sliding_succ
#print axioms KiwiLean.R229.D_cons_lo_expanding_succ
#print axioms KiwiLean.R229.D_cons_lo_expanding
#print axioms KiwiLean.R229.D_ratio_transition_lo
#print axioms KiwiLean.R229.D_ratio_transition_mid
#print axioms KiwiLean.R229.D_ratio_transition_hi
#print axioms KiwiLean.R229.D_ratio_cons

end KiwiLean.R229

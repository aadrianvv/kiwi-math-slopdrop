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

/-! ### Axiom audit -/

#print axioms KiwiLean.R229.D_zero_dim
#print axioms KiwiLean.R229.D_adjacent_cons

end KiwiLean.R229

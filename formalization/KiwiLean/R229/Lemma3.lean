import KiwiLean.R229.Support
import Mathlib.Tactic

/-!
# R229: Lemma 3 — nonnegativity, log-concavity and support of the truncated drops

The adjacent form of log-concavity was proved in `Drops2`, and the support formula in `Support`.  Here
they are combined: an adjacent-log-concave nonnegative sequence with interval support satisfies the
manuscript's inequality `f (x-1) f y ≤ f x f (y-1)` for `x ≤ y`, and the truncated drops satisfy it in
every dimension.
-/

set_option maxHeartbeats 1000000

namespace KiwiLean.R229
open Finset

/-- A nonnegative adjacent-log-concave sequence with interval support is log-concave. -/
theorem lc_of_adjacent (f : ℤ → ℤ) (hf : ∀ s, 0 ≤ f s)
    (hadj : ∀ k, f (k - 1) * f (k + 1) ≤ f k * f k)
    (hmid : ∀ a b t : ℤ, a ≤ t → t ≤ b → 0 < f a → 0 < f b → 0 < f t) :
    ∀ x y, x ≤ y → f (x - 1) * f y ≤ f x * f (y - 1) := by
  have hkey : ∀ n : ℕ, ∀ x : ℤ, (∀ t, x - 1 ≤ t → t ≤ x + (n : ℤ) → 0 < f t) →
      f (x - 1) * f (x + (n : ℤ)) ≤ f x * (f (x + (n : ℤ) - 1)) := by
    intro n
    induction n with
    | zero =>
      intro x _
      simp only [Nat.cast_zero, add_zero]
      exact le_of_eq (by ring)
    | succ n ih =>
      intro x hx
      have hxn : 0 < f (x + (n : ℤ)) := hx _ (by omega) (by omega)
      have hadj' := hadj (x + (n : ℤ))
      have ih' : f (x - 1) * f (x + (n : ℤ)) ≤ f x * f (x + (n : ℤ) - 1) :=
        ih x (fun t h1 h2 => hx t h1 (by omega))
      have hcast : x + (((n + 1 : ℕ)) : ℤ) = x + (n : ℤ) + 1 := by push_cast; ring
      rw [hcast, show x + (n : ℤ) + 1 - 1 = x + (n : ℤ) from by ring]
      refine le_of_mul_le_mul_right ?_ hxn
      calc (f (x - 1) * f (x + (n : ℤ) + 1)) * f (x + (n : ℤ))
          = (f (x - 1) * f (x + (n : ℤ))) * f (x + (n : ℤ) + 1) := by ring
        _ ≤ (f x * f (x + (n : ℤ) - 1)) * f (x + (n : ℤ) + 1) :=
            mul_le_mul_of_nonneg_right ih' (hf _)
        _ = f x * (f (x + (n : ℤ) - 1) * f (x + (n : ℤ) + 1)) := by ring
        _ ≤ f x * (f (x + (n : ℤ)) * f (x + (n : ℤ))) :=
            mul_le_mul_of_nonneg_left hadj' (hf x)
        _ = (f x * f (x + (n : ℤ))) * f (x + (n : ℤ)) := by ring
  intro x y hxy
  by_cases h1 : f (x - 1) = 0
  · rw [h1, zero_mul]
    exact mul_nonneg (hf x) (hf (y - 1))
  by_cases h2 : f y = 0
  · rw [h2, mul_zero]
    exact mul_nonneg (hf x) (hf (y - 1))
  have hx1 : 0 < f (x - 1) := by
    rcases lt_or_eq_of_le (hf (x - 1)) with h | h
    · exact h
    · exact absurd h.symm h1
  have hy : 0 < f y := by
    rcases lt_or_eq_of_le (hf y) with h | h
    · exact h
    · exact absurd h.symm h2
  have hyx : (((y - x).toNat : ℕ) : ℤ) = y - x := Int.toNat_of_nonneg (by omega)
  have key := hkey (y - x).toNat x (fun t h1' h2' =>
    hmid (x - 1) y t h1' (by rw [hyx] at h2'; omega) hx1 hy)
  rw [hyx] at key
  rw [show x + (y - x) = y from by ring] at key
  exact key

/-- The truncated drops of the empty box are the unit mass. -/
theorem D_adjacent_zero (V : Fin 0 → ℕ) (k : ℤ) :
    D V (k - 1) * D V (k + 1) ≤ D V k * D V k := by
  have h : ∀ j : ℤ, D V j = if j = 0 then 1 else 0 := D_zero_dim V
  rw [h (k - 1), h (k + 1), h k]
  rcases eq_or_ne k 0 with h0 | h0
  · subst h0; norm_num
  · rcases eq_or_ne k 1 with h1 | h1
    · subst h1; norm_num
    · rcases eq_or_ne k (-1) with h2 | h2
      · subst h2; norm_num
      · have h3 : k - 1 ≠ 0 := by omega
        have h4 : k + 1 ≠ 0 := by omega
        simp [h0, h3, h4]

/-- The truncated drops of the empty box satisfy the log-concavity inequality. -/
theorem D_lc_zero (V : Fin 0 → ℕ) : ∀ x y : ℤ, x ≤ y → D V (x - 1) * D V y ≤ D V x * D V (y - 1) := by
  intro x y hxy
  have h : ∀ j : ℤ, D V j = if j = 0 then 1 else 0 := D_zero_dim V
  rw [h (x - 1), h y, h x, h (y - 1)]
  rcases eq_or_ne x y with h1 | h1
  · subst h1
    split_ifs <;> norm_num
  · have hlt : x < y := lt_of_le_of_ne hxy h1
    have hne : x - 1 ≠ 0 ∨ y ≠ 0 := by omega
    rcases hne with h2 | h2
    · simp only [h2, ite_false]
      split_ifs <;> norm_num
    · simp only [h2, ite_false]
      split_ifs <;> norm_num

/-- **Lemma 3**: the truncated drops are nonnegative, log-concave and positive exactly on their support,
in every dimension. -/
theorem D_lc (r : ℕ) : ∀ (V : Fin r → ℕ) (x y : ℤ),
    x ≤ y → D V (x - 1) * D V y ≤ D V x * D V (y - 1) := by
  induction r with
  | zero => exact D_lc_zero
  | succ r ih =>
    intro V x y hxy
    obtain ⟨a, R, rfl⟩ : ∃ a R, V = Fin.cons a R := ⟨V 0, Fin.tail V, (Fin.cons_self_tail V).symm⟩
    have hf : ∀ s, 0 ≤ D R s := D_nonneg r R
    have hlcR := ih R
    have hadj : ∀ k, D (Fin.cons a R) (k - 1) * D (Fin.cons a R) (k + 1)
        ≤ D (Fin.cons a R) k * D (Fin.cons a R) k := fun k =>
      D_adjacent_cons a R k hf hlcR
    have hpos := D_pos_iff (r + 1) (Fin.cons a R)
    refine lc_of_adjacent (fun s => D (Fin.cons a R) s) (D_nonneg (r + 1) (Fin.cons a R)) hadj ?_ x y hxy
    intro a b t hat htb ha hb
    obtain ⟨ha1, -, ha3⟩ := (hpos a).mp ha
    obtain ⟨-, hb2, -⟩ := (hpos b).mp hb
    exact (hpos t).mpr ⟨by linarith, by linarith, fun i => le_trans (ha3 i) hat⟩

/-! ### Axiom audit -/

#print axioms KiwiLean.R229.lc_of_adjacent
#print axioms KiwiLean.R229.D_lc_zero
#print axioms KiwiLean.R229.D_lc

end KiwiLean.R229

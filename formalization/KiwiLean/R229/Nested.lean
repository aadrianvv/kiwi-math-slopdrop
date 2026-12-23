import KiwiLean.R229.Drops
import Mathlib.Tactic

/-!
# R229: comparison of nested boxes

Raising a coordinate of a box and shifting the degree can only raise the truncated drop
(inequality (3) of the manuscript).  The proof is the manuscript's: one coordinate at a time, then a
comparison of the two `D_cons` interval sums with a common head.
-/

namespace KiwiLean.R229
open Finset

variable {r : ℕ}

theorem toNat_add_one {x : ℤ} (h : 0 ≤ x) : (x + 1).toNat = x.toNat + 1 := by
  have h1 := Int.toNat_add (a := x) (b := 1) h (by norm_num : (0 : ℤ) ≤ 1)
  simpa using h1

/-- Incrementing the head coordinate leaves the lower limit of the recursion in place. -/
theorem lo_step (a : ℕ) (R : Fin r → ℕ) (k : ℤ) :
    lo (a + 1) R (k + 1) = lo a R k := by
  simp only [lo, nint_cons]
  push_cast
  congr 1 <;> ring

/-- **One-coordinate step of the nested-box comparison.** -/
theorem D_step (a : ℕ) (R : Fin r → ℕ) (k : ℤ) :
    D (Fin.cons a R) k ≤ D (Fin.cons (a + 1) R) (k + 1) := by
  by_cases hk : lo a R k ≤ k + 1
  · have hx : (0 : ℤ) ≤ k - lo a R k + 1 := by omega
    have hlen : (k + 1 - lo a R k + 1).toNat = (k - lo a R k + 1).toNat + 1 := by
      have h : k + 1 - lo a R k + 1 = (k - lo a R k + 1) + 1 := by ring
      rw [h, toNat_add_one hx]
    rw [D_cons, D_cons, lo_step, hlen, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (D_nonneg r R _)
  · have hk' : k + 1 < lo a R k := not_le.mp hk
    have hR : 2 * k < nint (Fin.cons a R) := by
      rcases le_total (k - (a : ℤ)) (nint (Fin.cons a R) - k) with h | h
      · have hlo : lo a R k = nint (Fin.cons a R) - k := max_eq_right h
        omega
      · have hlo : lo a R k = k - (a : ℤ) := max_eq_left h
        have : (0 : ℤ) ≤ (a : ℤ) := by positivity
        omega
    have hR' : 2 * (k + 1) < nint (Fin.cons (a + 1) R) := by
      rw [nint_cons]
      push_cast
      rcases le_total (k - (a : ℤ)) (nint R + (a : ℤ) - k) with h | h
      · have hlo : lo a R k = nint R + (a : ℤ) - k := by
          rw [lo, nint_cons]
          exact max_eq_right h
        omega
      · have hlo : lo a R k = k - (a : ℤ) := by
          rw [lo, nint_cons]
          exact max_eq_left h
        have : (0 : ℤ) ≤ (a : ℤ) := by positivity
        omega
    rw [D_nonpos_below (by omega), D_nonpos_below (by omega)]

/-- Range sums of nonnegative summands are monotone in the length. -/
theorem sum_range_mono (f : ℤ → ℤ) (hf : ∀ s, 0 ≤ f s) {n m : ℕ} (h : n ≤ m) :
    (∑ t ∈ Finset.range n, f t) ≤ ∑ t ∈ Finset.range m, f t :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
    (fun x _ _ => hf x)

/-- Extending a segment sum downwards and upwards can only increase it. -/
theorem sum_range_le (f : ℤ → ℤ) (hf : ∀ s, 0 ≤ f s) {c L k k' : ℤ} (hL : L ≤ c) (hkk : k ≤ k') :
    (∑ t ∈ Finset.range ((k - c + 1).toNat), f (c + t))
      ≤ ∑ t ∈ Finset.range ((k' - L + 1).toNat), f (L + t) := by
  by_cases hc : 0 ≤ k - c + 1
  · have hd : (0 : ℤ) ≤ c - L := by omega
    have hkk' : (0 : ℤ) ≤ k' - c + 1 := by omega
    have hsplit : k' - L + 1 = (c - L) + (k' - c + 1) := by ring
    have hcast : L + (((c - L).toNat : ℕ) : ℤ) = c := by
      have h := Int.toNat_of_nonneg hd
      linarith
    have hmono : (k - c + 1).toNat ≤ (k' - c + 1).toNat := by
      have h1 : (((k - c + 1).toNat : ℕ) : ℤ) = k - c + 1 := Int.toNat_of_nonneg hc
      have h2 : (((k' - c + 1).toNat : ℕ) : ℤ) = k' - c + 1 := Int.toNat_of_nonneg hkk'
      omega
    have hB : (∑ t ∈ Finset.range ((k' - c + 1).toNat),
          f (L + ((((c - L).toNat + t : ℕ) : ℤ))))
        = ∑ t ∈ Finset.range ((k' - c + 1).toNat), f (c + (t : ℤ)) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      congr 1
      push_cast
      linarith
    rw [hsplit, Int.toNat_add hd hkk', Finset.sum_range_add, hB]
    have hfirst : (0 : ℤ) ≤ ∑ t ∈ Finset.range ((c - L).toNat), f (L + (t : ℤ)) :=
      Finset.sum_nonneg (fun t _ => hf _)
    refine le_trans (sum_range_mono (fun t => f (c + (t : ℤ))) (fun t => hf _) hmono) ?_
    exact le_add_of_nonneg_left hfirst
  · have hzero : (k - c + 1).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    rw [hzero]
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Finset.sum_nonneg (fun t _ => hf _)

/-- Iterating the one-coordinate step. -/
theorem D_step_iter (R : Fin r → ℕ) (c m : ℕ) (k : ℤ) :
    D (Fin.cons c R) k ≤ D (Fin.cons (c + m) R) (k + (m : ℤ)) := by
  induction m with
  | zero => simp
  | succ n ih =>
    refine le_trans ih ?_
    have harg : k + ((n + 1 : ℕ) : ℤ) = k + (n : ℤ) + 1 := by push_cast; ring
    rw [harg]
    have hc : c + (n + 1) = c + n + 1 := by omega
    rw [hc]
    exact D_step (c + n) R (k + (n : ℤ))

theorem nint_mono {R S : Fin r → ℕ} (h : ∀ i, S i ≤ R i) : nint S ≤ nint R := by
  have hd : deg S ≤ deg R := Finset.sum_le_sum (fun i _ => h i)
  rw [nint, nint]
  exact_mod_cast hd

/-- Two boxes with a common head coordinate: the nested one has the larger drop. -/
theorem D_cons_le_cons (c : ℕ) (R S : Fin r → ℕ) (hd0 : nint S ≤ nint R)
    (ih : ∀ m : ℤ, D S m ≤ D R (m + (nint R - nint S))) (k : ℤ) :
    D (Fin.cons c S) k ≤ D (Fin.cons c R) (k + (nint R - nint S)) := by
  have hd : (0 : ℤ) ≤ nint R - nint S := by linarith
  have hL : lo c R (k + (nint R - nint S)) ≤ lo c S k + (nint R - nint S) := by
    have h1 : lo c R (k + (nint R - nint S))
        = max (k + (nint R - nint S) - (c : ℤ)) (nint S + (c : ℤ) - k) := by
      rw [lo, nint_cons]
      congr 1
      ring
    have h2 : lo c S k = max (k - (c : ℤ)) (nint S + (c : ℤ) - k) := by
      rw [lo, nint_cons]
    rw [h1, h2]
    refine max_le ?_ ?_
    · have hle := le_max_left (k - (c : ℤ)) (nint S + (c : ℤ) - k)
      have he : k + (nint R - nint S) - (c : ℤ) = (k - (c : ℤ)) + (nint R - nint S) := by ring
      rw [he]
      linarith
    · have hle := le_max_right (k - (c : ℤ)) (nint S + (c : ℤ) - k)
      linarith
  rw [D_cons, D_cons]
  by_cases hk : 0 ≤ k - lo c S k + 1
  · have hlen1 : (k + (nint R - nint S) - (lo c S k + (nint R - nint S)) + 1).toNat
        = (k - lo c S k + 1).toNat := by
      congr 1
      ring
    have hstep1 : (∑ t ∈ Finset.range ((k - lo c S k + 1).toNat), D S (lo c S k + (t : ℤ)))
        ≤ ∑ t ∈ Finset.range ((k - lo c S k + 1).toNat),
            D R ((lo c S k + (nint R - nint S)) + (t : ℤ)) := by
      refine Finset.sum_le_sum (fun t _ => ?_)
      have h := ih (lo c S k + (t : ℤ))
      rw [show lo c S k + (t : ℤ) + (nint R - nint S)
          = (lo c S k + (nint R - nint S)) + (t : ℤ) from by ring] at h
      exact h
    have hstep2 : (∑ t ∈ Finset.range ((k - lo c S k + 1).toNat),
          D R ((lo c S k + (nint R - nint S)) + (t : ℤ)))
        ≤ ∑ t ∈ Finset.range ((k + (nint R - nint S) - lo c R (k + (nint R - nint S)) + 1).toNat),
            D R (lo c R (k + (nint R - nint S)) + (t : ℤ)) := by
      have h := sum_range_le (fun s => D R s) (fun s => D_nonneg r R s)
        (c := lo c S k + (nint R - nint S)) (L := lo c R (k + (nint R - nint S)))
        (k := k + (nint R - nint S)) (k' := k + (nint R - nint S)) hL (le_refl _)
      rwa [hlen1] at h
    exact le_trans hstep1 hstep2
  · have hz : (k - lo c S k + 1).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    rw [hz]
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Finset.sum_nonneg (fun m _ => D_nonneg r R _)

/-- **Inequality (3)**: a nested box has larger truncated drops at the shifted degree. -/
theorem D_mono (r : ℕ) : ∀ (A C : Fin r → ℕ), (∀ i, C i ≤ A i) → ∀ k : ℤ,
    D C k ≤ D A (k + (nint A - nint C)) := by
  induction r with
  | zero =>
    intro A C _ k
    have hAC : A = C := funext (fun i => i.elim0)
    rw [hAC]
    simp
  | succ r ih =>
    intro A C hle k
    have hA : A = Fin.cons (A 0) (Fin.tail A) := (Fin.cons_self_tail A).symm
    have hC : C = Fin.cons (C 0) (Fin.tail C) := (Fin.cons_self_tail C).symm
    rw [hA, hC]
    have hc : C 0 ≤ A 0 := hle 0
    have ht : ∀ i, Fin.tail C i ≤ Fin.tail A i := fun i => hle i.succ
    have hshift : nint (Fin.cons (A 0) (Fin.tail A)) - nint (Fin.cons (C 0) (Fin.tail C))
        = ((A 0 - C 0 : ℕ) : ℤ) + (nint (Fin.tail A) - nint (Fin.tail C)) := by
      rw [nint_cons, nint_cons]
      have : ((A 0 - C 0 : ℕ) : ℤ) = (A 0 : ℤ) - (C 0 : ℤ) := by
        push_cast [Nat.cast_sub hc]
        ring
      rw [this]
      ring
    have h1 : D (Fin.cons (C 0) (Fin.tail C)) k
        ≤ D (Fin.cons (C 0) (Fin.tail A)) (k + (nint (Fin.tail A) - nint (Fin.tail C))) :=
      D_cons_le_cons (C 0) (Fin.tail A) (Fin.tail C) (nint_mono ht)
        (ih (Fin.tail A) (Fin.tail C) ht) k
    have h2 : D (Fin.cons (C 0) (Fin.tail A)) (k + (nint (Fin.tail A) - nint (Fin.tail C)))
        ≤ D (Fin.cons (C 0 + (A 0 - C 0)) (Fin.tail A))
            (k + (nint (Fin.tail A) - nint (Fin.tail C)) + ((A 0 - C 0 : ℕ) : ℤ)) :=
      D_step_iter (Fin.tail A) (C 0) (A 0 - C 0) _
    have h3 : C 0 + (A 0 - C 0) = A 0 := Nat.add_sub_cancel' hc
    rw [h3] at h2
    have harg : k + (nint (Fin.tail A) - nint (Fin.tail C)) + ((A 0 - C 0 : ℕ) : ℤ)
        = k + (nint (Fin.cons (A 0) (Fin.tail A)) - nint (Fin.cons (C 0) (Fin.tail C))) := by
      rw [hshift]; ring
    rw [harg] at h2
    exact le_trans h1 h2

/-! ### Axiom audit -/

#print axioms KiwiLean.R229.D_step
#print axioms KiwiLean.R229.sum_range_le
#print axioms KiwiLean.R229.D_step_iter
#print axioms KiwiLean.R229.D_cons_le_cons
#print axioms KiwiLean.R229.D_mono

end KiwiLean.R229

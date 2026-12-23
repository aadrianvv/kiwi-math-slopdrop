import KiwiLean.R229.Drops2
import Mathlib.Tactic

/-!
# R229: the support of the truncated drops

Lemma 3 of the manuscript states that `D_V` is positive precisely on `[B_V, n_V]`.  This file proves the
equivalent unrolled form: `D_V k > 0` exactly when `2k ≥ n_V`, `k ≤ n_V` and `k` dominates every
coordinate of `V`.  The proof is the manuscript's induction on the number of coordinates, run on the
interval sum of equation (1).
-/

set_option maxHeartbeats 1000000

namespace KiwiLean.R229
open Finset

variable {r : ℕ}

/-- A coordinate of a box never exceeds its total degree. -/
theorem coord_le_nint (V : Fin r → ℕ) (i : Fin r) : ((V i : ℕ) : ℤ) ≤ nint V := by
  have h : V i ≤ deg V := Finset.single_le_sum (fun j _ => Nat.zero_le (V j)) (Finset.mem_univ i)
  rw [nint]
  exact_mod_cast h

/-- A nonnegative sequence has a positive interval sum exactly when one of its terms is positive. -/
theorem F_pos (hf : ∀ s, 0 ≤ f s) (i j : ℤ) :
    0 < F f i j ↔ ∃ s, i ≤ s ∧ s ≤ j ∧ 0 < f s := by
  constructor
  · intro h
    by_contra hcon
    have hle : ∀ s, i ≤ s → s ≤ j → f s ≤ 0 := by
      intro s h1 h2
      by_contra hpos
      exact hcon ⟨s, h1, h2, lt_of_not_ge hpos⟩
    have : F f i j ≤ 0 := by
      rw [F]
      exact Finset.sum_nonpos (fun x hx => hle x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2)
    linarith
  · rintro ⟨s, h1, h2, h3⟩
    have hmem : s ∈ Finset.Icc i j := Finset.mem_Icc.mpr ⟨h1, h2⟩
    have := Finset.single_le_sum (f := f) (fun x _ => hf x) hmem
    rw [F]
    linarith

/-- **The support of the truncated drops**: `D_V k > 0` exactly on the upper half, below the total degree
and above every coordinate. -/
theorem D_pos_iff (r : ℕ) : ∀ (V : Fin r → ℕ) (k : ℤ),
    0 < D V k ↔ (2 * k ≥ nint V ∧ k ≤ nint V ∧ ∀ i, ((V i : ℕ) : ℤ) ≤ k) := by
  induction r with
  | zero =>
    intro V k
    have hn : nint V = 0 := by simp [nint, deg]
    rw [D_zero_dim]
    constructor
    · intro h
      by_cases hk : k = 0
      · subst hk
        exact ⟨by omega, by omega, fun i => i.elim0⟩
      · simp [hk] at h
    · rintro ⟨h1, h2, -⟩
      have hk : k = 0 := by omega
      subst hk
      simp
  | succ r ih =>
    intro V k
    obtain ⟨a, R, rfl⟩ : ∃ a R, V = Fin.cons a R := ⟨V 0, Fin.tail V, (Fin.cons_self_tail V).symm⟩
    have hf : ∀ s, 0 ≤ D R s := D_nonneg r R
    have hmax : ∀ m : ℤ, lo a R m = max (m - (a : ℤ)) (nint R + (a : ℤ) - m) := by
      intro m
      rw [lo, nint_cons]
    rw [D_cons_F (a := a) (R := R) (m := k), F_pos hf, nint_cons]
    constructor
    · rintro ⟨s, hlo, hsk, hs⟩
      obtain ⟨h2s, hsn, hcoord⟩ := (ih R s).mp hs
      have hlo1 : k - (a : ℤ) ≤ s := by
        rw [hmax k] at hlo
        exact le_trans (le_max_left _ _) hlo
      have hlo2 : nint R + (a : ℤ) - k ≤ s := by
        rw [hmax k] at hlo
        exact le_trans (le_max_right _ _) hlo
      refine ⟨by omega, by omega, ?_⟩
      intro i
      refine Fin.cases ?_ ?_ i
      · show ((a : ℕ) : ℤ) ≤ k
        omega
      · intro j
        exact le_trans (hcoord j) hsk
    · rintro ⟨h2k, hkn, hcoord⟩
      have hak : ((a : ℕ) : ℤ) ≤ k := hcoord 0
      have hcoordR : ∀ i : Fin r, ((R i : ℕ) : ℤ) ≤ k := fun i => hcoord i.succ
      have hcoord' : ∀ i, ((R i : ℕ) : ℤ) ≤ min k (nint R) := fun i =>
        le_min (hcoordR i) (coord_le_nint R i)
      refine ⟨min k (nint R), ?_, min_le_left _ _, ?_⟩
      · rw [hmax k]
        refine max_le ?_ ?_
        · exact le_min (by omega) (by omega)
        · exact le_min (by omega) (by omega)
      · refine (ih R (min k (nint R))).mpr ⟨?_, min_le_right _ _, hcoord'⟩
        rcases le_total k (nint R) with h | h
        · rw [min_eq_left h]
          omega
        · rw [min_eq_right h]
          have := nint_nonneg R
          omega

/-! ### Axiom audit -/

#print axioms KiwiLean.R229.coord_le_nint
#print axioms KiwiLean.R229.F_pos
#print axioms KiwiLean.R229.D_pos_iff

end KiwiLean.R229

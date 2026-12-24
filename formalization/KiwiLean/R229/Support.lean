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

/-- The induction step of the chain: adjacent comparison plus cancellation at a positive denominator. -/
theorem D_ratio_pair_aux (a : ℕ) (R : Fin r → ℕ) (k : ℤ)
    (hf : ∀ s, 0 ≤ D R s)
    (hlc : ∀ x y : ℤ, x ≤ y → D R (x - 1) * D R y ≤ D R x * D R (y - 1)) :
    ∀ n : ℕ, D (Fin.cons a R) (k + (n : ℤ)) * D (Fin.cons (a + 1) R) k
      ≤ D (Fin.cons a R) k * D (Fin.cons (a + 1) R) (k + (n : ℤ)) := by
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    exact le_rfl
  | succ m ih =>
    set C : Fin (r + 1) → ℕ := Fin.cons a R with hC
    set A : Fin (r + 1) → ℕ := Fin.cons (a + 1) R with hA
    have hadj := D_ratio_cons a R (k + (m : ℤ)) hf hlc
    rw [← hC, ← hA] at hadj
    have e : k + ((m + 1 : ℕ) : ℤ) = k + (m : ℤ) + 1 := by push_cast; ring
    rw [e]
    have hAn : 0 ≤ D A (k + (m : ℤ)) := D_nonneg (r + 1) _ _
    have hA1 : 0 ≤ D A (k + (m : ℤ) + 1) := D_nonneg (r + 1) _ _
    have hC1 : 0 ≤ D C (k + (m : ℤ) + 1) := D_nonneg (r + 1) _ _
    have hCk : 0 ≤ D C k := D_nonneg (r + 1) _ _
    rcases lt_or_ge 0 (D A (k + (m : ℤ))) with hpos | hnonpos
    · by_contra hcon
      have hlt : D C k * D A (k + (m : ℤ) + 1) < D C (k + (m : ℤ) + 1) * D A k := not_le.mp hcon
      have hP : D A (k + (m : ℤ)) * (D C k * D A (k + (m : ℤ) + 1))
          < D A (k + (m : ℤ)) * (D C (k + (m : ℤ) + 1) * D A k) :=
        mul_lt_mul_of_pos_left hlt hpos
      have hkey : D A (k + (m : ℤ)) * (D C (k + (m : ℤ) + 1) * D A k)
          ≤ D A (k + (m : ℤ)) * (D C k * D A (k + (m : ℤ) + 1)) := by
        calc D A (k + (m : ℤ)) * (D C (k + (m : ℤ) + 1) * D A k)
            = (D C (k + (m : ℤ) + 1) * D A (k + (m : ℤ))) * D A k := by ring
          _ ≤ (D C (k + (m : ℤ)) * D A (k + (m : ℤ) + 1)) * D A k :=
              mul_le_mul_of_nonneg_right hadj (D_nonneg (r + 1) A k)
          _ = D A (k + (m : ℤ) + 1) * (D C (k + (m : ℤ)) * D A k) := by ring
          _ ≤ D A (k + (m : ℤ) + 1) * (D C k * D A (k + (m : ℤ))) :=
              mul_le_mul_of_nonneg_left ih hA1
          _ = D A (k + (m : ℤ)) * (D C k * D A (k + (m : ℤ) + 1)) := by ring
      linarith [hP, hkey]
    · have hz : D A (k + (m : ℤ)) = 0 := le_antisymm hnonpos hAn
      rcases lt_or_ge 0 (D A k) with hkpos | hknonpos
      · have hzA : D A (k + (m : ℤ) + 1) = 0 := by
          rcases lt_or_ge 0 (D A (k + (m : ℤ) + 1)) with hpos2 | hnp
          · have h1 := (D_pos_iff (r + 1) A (k + (m : ℤ) + 1)).mp hpos2
            obtain ⟨-, hle2, hAi⟩ := h1
            have h2 := (D_pos_iff (r + 1) A k).mp hkpos
            obtain ⟨h2a, -, h2c⟩ := h2
            have hcontra : 0 < D A (k + (m : ℤ)) := by
              rw [D_pos_iff (r + 1) A (k + (m : ℤ))]
              exact ⟨by omega, by omega, fun i => by
                have hi := h2c i
                have hi2 := hAi i
                omega⟩
            rw [hz] at hcontra
            exact absurd hcontra (lt_irrefl 0)
          · exact le_antisymm hnp (D_nonneg (r + 1) _ _)
        have hzC : D C (k + (m : ℤ) + 1) = 0 := by
          rcases lt_or_ge 0 (D C (k + (m : ℤ) + 1)) with hpos2 | hnp
          · have h1 := (D_pos_iff (r + 1) C (k + (m : ℤ) + 1)).mp hpos2
            obtain ⟨-, hle2, hCi⟩ := h1
            have h2 := (D_pos_iff (r + 1) A k).mp hkpos
            obtain ⟨h2a, -, h2c⟩ := h2
            have hnc : nint C ≤ nint A := by
              rw [hC, hA, nint_cons, nint_cons]
              push_cast
              omega
            have hcontra : 0 < D A (k + (m : ℤ)) := by
              rw [D_pos_iff (r + 1) A (k + (m : ℤ))]
              exact ⟨by omega, by omega, fun i => by
                have hi := h2c i
                have hi2 := hCi i
                omega⟩
            rw [hz] at hcontra
            exact absurd hcontra (lt_irrefl 0)
          · exact le_antisymm hnp (D_nonneg (r + 1) _ _)
        rw [hzA, hzC, zero_mul, mul_zero]
      · have hzk : D A k = 0 := le_antisymm hknonpos (D_nonneg (r + 1) _ _)
        have hL : D C (k + (m : ℤ) + 1) * D A k = 0 := by rw [hzk, mul_zero]
        rw [hL]
        exact mul_nonneg (D_nonneg (r + 1) _ _) (D_nonneg (r + 1) _ _)

/-- **Lemma 4 (4) for a single-coordinate pair, all degrees.** -/
theorem D_ratio_pair (a : ℕ) (R : Fin r → ℕ) {k ℓ : ℤ}
    (hf : ∀ s, 0 ≤ D R s)
    (hlc : ∀ x y : ℤ, x ≤ y → D R (x - 1) * D R y ≤ D R x * D R (y - 1)) (hk : k ≤ ℓ) :
    D (Fin.cons a R) ℓ * D (Fin.cons (a + 1) R) k
      ≤ D (Fin.cons a R) k * D (Fin.cons (a + 1) R) ℓ := by
  have hn : (((ℓ - k).toNat : ℕ) : ℤ) = ℓ - k := Int.toNat_of_nonneg (by omega)
  have h := D_ratio_pair_aux a R k hf hlc (ℓ - k).toNat
  rwa [show k + (((ℓ - k).toNat : ℕ) : ℤ) = ℓ from by rw [hn]; ring] at h

/-! ### Axiom audit -/

#print axioms KiwiLean.R229.coord_le_nint
#print axioms KiwiLean.R229.F_pos
#print axioms KiwiLean.R229.D_pos_iff
#print axioms KiwiLean.R229.D_ratio_pair_aux
#print axioms KiwiLean.R229.D_ratio_pair

end KiwiLean.R229

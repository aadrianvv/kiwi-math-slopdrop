module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Prime.Lemmas
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Prime.Int

import Mathlib.Tactic.Ring

/-!
# Residue classes of a split integer polynomial

On a residue class, each root in that class contributes one factor of the
prime and a scaled root. The factors from other classes contribute a unit
for divisibility by powers of that prime.
-/

@[expose] public section

namespace KiwiLean.AuditA3

open Finset

/-- The roots in the given class, translated and scaled by the prime. -/
def residueRoots {p : ℕ} (i : Fin p) (L : List ℤ) : List ℤ :=
  (L.filter fun a => decide ((p : ℤ) ∣ a - (i.val : ℤ))).map
    (fun a => (a - (i.val : ℤ)) / p)

/-- Place a list of roots in a prescribed class. -/
def placeRoots {p : ℕ} (i : Fin p) (L : List ℤ) : List ℤ :=
  L.map fun a => (i.val : ℤ) + (p : ℤ) * a

private theorem primeCast {p : ℕ} (hp : p.Prime) : Prime (p : ℤ) := by
  exact Nat.prime_iff_prime_int.mp hp

private theorem evaluation_factorization {p : ℕ} (hp : p.Prime) (i : Fin p)
    (y : ℤ) (L : List ℤ) :
    ∃ u : ℤ, ¬ (p : ℤ) ∣ u ∧
      (L.map (fun a => (i.val : ℤ) + (p : ℤ) * y - a)).prod =
        (p : ℤ) ^ (residueRoots i L).length *
          ((residueRoots i L).map (fun a => y - a)).prod * u := by
  induction L with
  | nil =>
    exact ⟨1, (primeCast hp).not_dvd_one, by simp [residueRoots]⟩
  | cons a L ih =>
    obtain ⟨u, hu, he⟩ := ih
    by_cases h : (p : ℤ) ∣ a - (i.val : ℤ)
    · have ha : (i.val : ℤ) + (p : ℤ) * y - a =
          (p : ℤ) * (y - (a - (i.val : ℤ)) / p) := by
        have hcancel := Int.ediv_mul_cancel h
        rw [mul_sub, mul_comm (p : ℤ) ((a - (i.val : ℤ)) / p), hcancel]
        ring
      have hr : residueRoots i (a :: L) = ((a - (i.val : ℤ)) / p) :: residueRoots i L := by
        simp [residueRoots, h]
      refine ⟨u, hu, ?_⟩
      rw [hr, List.map_cons, List.prod_cons, he, ha, List.length_cons, pow_succ,
        List.map_cons, List.prod_cons]
      ac_rfl
    · let b : ℤ := (i.val : ℤ) + (p : ℤ) * y - a
      have hb : ¬ (p : ℤ) ∣ b := by
        intro hd
        have h' := dvd_sub (dvd_mul_right (p : ℤ) y) hd
        change (p : ℤ) ∣ (p : ℤ) * y - ((i.val : ℤ) + (p : ℤ) * y - a) at h'
        exact h (by convert h' using 1; ring)
      have hr : residueRoots i (a :: L) = residueRoots i L := by simp [residueRoots, h]
      refine ⟨b * u, fun h' => ((primeCast hp).dvd_or_dvd h').elim hb hu, ?_⟩
      rw [List.map_cons, List.prod_cons, he, hr]
      change b * _ = _
      ac_rfl

private theorem pow_dvd_mul_pow_iff (p : ℤ) (hp : p ≠ 0) (t a : ℕ) (x : ℤ) :
    p ^ t ∣ p ^ a * x ↔ p ^ (t-a) ∣ x := by
  by_cases h : t ≤ a
  · rw [Nat.sub_eq_zero_of_le h, pow_zero]
    exact ⟨fun _ => one_dvd _, fun _ => (pow_dvd_pow p h).trans (dvd_mul_right _ _)⟩
  · have ht : a + (t-a) = t := Nat.add_sub_of_le (by omega)
    nth_rw 1 [← ht, pow_add]
    exact mul_dvd_mul_iff_left (pow_ne_zero _ hp)

/-- Exact reduction of the valuation condition along a residue class. -/
theorem split_eval_residue {p : ℕ} (hp : p.Prime) (i : Fin p)
    (y : ℤ) (L : List ℤ) (t : ℕ) :
    (p : ℤ) ^ t ∣ (L.map (fun a => (i.val : ℤ) + (p : ℤ) * y - a)).prod ↔
      (p : ℤ) ^ (t - (residueRoots i L).length) ∣
        ((residueRoots i L).map (fun a => y - a)).prod := by
  obtain ⟨u, hu, he⟩ := evaluation_factorization hp i y L
  rw [he]
  exact ⟨fun h => (pow_dvd_mul_pow_iff _ (primeCast hp).ne_zero _ _ _).mp
      ((primeCast hp).pow_dvd_of_dvd_mul_right t hu h),
    fun h => ((pow_dvd_mul_pow_iff _ (primeCast hp).ne_zero _ _ _).mpr h).mul_right u⟩

/-- With no roots in the residue class, a positive-precision root is impossible. -/
theorem split_eval_residue_empty {p : ℕ} (hp : p.Prime) (i : Fin p)
    (y : ℤ) (L : List ℤ) {t : ℕ} (ht : 0 < t) (hL : residueRoots i L = []) :
    ¬ (p : ℤ) ^ t ∣ (L.map (fun a => (i.val : ℤ) + (p : ℤ) * y - a)).prod := by
  rw [split_eval_residue hp, hL, List.length_nil, Nat.sub_zero, List.map_nil, List.prod_nil]
  exact fun h => (primeCast hp).not_dvd_one
    ((pow_one (p : ℤ) ▸ pow_dvd_pow (p : ℤ) ht).trans h)

/-- Every integer belongs to exactly one of the indexed residue classes. -/
theorem unique_residue {p : ℕ} (hp : 0 < p) (a : ℤ) :
    ∃ j : Fin p, ∀ i : Fin p, (p : ℤ) ∣ a - (i.val : ℤ) ↔ i = j := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hlo := Int.emod_nonneg a hpZ.ne'
  have hhi := Int.emod_lt_of_pos a hpZ
  let j : Fin p := ⟨(a % (p : ℤ)).toNat, by omega⟩
  have hj : (j.val : ℤ) = a % (p : ℤ) := Int.toNat_of_nonneg hlo
  refine ⟨j, fun i => ?_⟩
  rw [← Int.modEq_iff_dvd]
  change ((i.val : ℤ) % (p : ℤ) = a % (p : ℤ)) ↔ i = j
  have hi : (i.val : ℤ) < p := by exact_mod_cast i.isLt
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hi, ← hj]
  exact_mod_cast Fin.val_inj

/-- The degrees of the scaled factors add up to the original degree. -/
theorem sum_residueRoots_length {p : ℕ} (hp : 0 < p) (L : List ℤ) :
    (∑ i : Fin p, (residueRoots i L).length) = L.length := by
  induction L with
  | nil => simp [residueRoots]
  | cons a L ih =>
    obtain ⟨j, hj⟩ := unique_residue hp a
    have hl (i : Fin p) :
        (residueRoots i (a :: L)).length =
          (if i = j then 1 else 0) + (residueRoots i L).length := by
      by_cases h : i = j
      · subst i
        have hd := (hj j).mpr rfl
        simp [residueRoots, hd, Nat.add_comm]
      · have hd := fun h' => h ((hj i).mp h')
        simp only [residueRoots, List.filter_cons, decide_eq_false_iff_not.mpr hd,
          Bool.false_eq_true, ↓reduceIte, h, Nat.zero_add]
    simp [hl, sum_add_distrib, ih, Nat.add_comm]

/-- Placing roots in one class leaves all other buckets empty. -/
theorem residueRoots_placeRoots {p : ℕ} (hp : 0 < p) (i j : Fin p) (L : List ℤ) :
    residueRoots i (placeRoots j L) = if i = j then L else [] := by
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  obtain ⟨k, hk⟩ := unique_residue hp (j.val : ℤ)
  have hjk : j = k := (hk j).mp (by simp)
  have hd (a : ℤ) : (p : ℤ) ∣ (j.val : ℤ) + (p : ℤ) * a - (i.val : ℤ) ↔ i = j := by
    rw [show (j.val : ℤ) + (p : ℤ) * a - (i.val : ℤ) =
        (j.val : ℤ) - (i.val : ℤ) + (p : ℤ) * a by ring]
    rw [dvd_add_left (dvd_mul_right _ _), hk i, ← hjk]
  induction L with
  | nil => simp [residueRoots, placeRoots]
  | cons a L ih =>
    by_cases h : i = j
    · subst i
      simp only [↓reduceIte] at ih ⊢
      change residueRoots j (((j.val : ℤ) + (p : ℤ) * a) :: placeRoots j L) = _
      have ha : (p : ℤ) ∣ (p : ℤ) * a := dvd_mul_right _ _
      simp only [residueRoots, List.filter_cons, decide_eq_true_iff.mpr ha, ↓reduceIte,
        List.map_cons, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hpZ] at ih ⊢
      rw [ih]
    · simp only [h, ↓reduceIte] at ih ⊢
      change residueRoots i (((j.val : ℤ) + (p : ℤ) * a) :: placeRoots j L) = _
      have ha : ¬ (p : ℤ) ∣ (j.val : ℤ) + (p : ℤ) * a - (i.val : ℤ) :=
        fun h' => h ((hd a).mp h')
      simpa only [residueRoots, List.filter_cons, decide_eq_false_iff_not.mpr ha,
        Bool.false_eq_true, ↓reduceIte] using ih

/-- Put an independently selected root list into each class. -/
def assembleRoots (p : ℕ) (L : Fin p → List ℤ) : List ℤ :=
  (List.finRange p).flatMap fun i => placeRoots i (L i)

theorem residueRoots_assembleRoots {p : ℕ} (hp : 0 < p) (L : Fin p → List ℤ) (i : Fin p) :
    residueRoots i (assembleRoots p L) = L i := by
  unfold assembleRoots
  have h (l : List (Fin p)) :
      residueRoots i (l.flatMap fun j => placeRoots j (L j)) =
        l.flatMap fun j => residueRoots i (placeRoots j (L j)) := by
    simp [residueRoots, List.filter_flatMap, List.map_flatMap]
  rw [h]
  simp_rw [residueRoots_placeRoots hp]
  have h' (l : List (Fin p)) (hn : l.Nodup) :
      (l.flatMap fun j => if i = j then L j else []) = if i ∈ l then L i else [] := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.nodup_cons] at hn
      rw [List.flatMap_cons, ih hn.2]
      by_cases he : i = j
      · subst j
        simp [hn.1]
      · simp [he]
  rw [h' _ (List.nodup_finRange p), ite_eq_left (List.mem_finRange i)]

#print axioms split_eval_residue
#print axioms residueRoots_assembleRoots

end KiwiLean.AuditA3

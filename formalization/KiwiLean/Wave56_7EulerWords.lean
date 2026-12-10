module

public import KiwiLean.Wave56_7West
public import KiwiLean.Wave56_7FiniteCore

import Mathlib.Algebra.BigOperators.Group.List.Basic

import Mathlib.Data.List.GetD

/-! Counting largest-letter insertions identifies the Eulerian recurrence
with the descent polynomial of actual permutations. -/

@[expose] public section
namespace KiwiLean.Wave56_7

open List Polynomial

private theorem desc_le (w : List ℕ) : westDescents w ≤ w.length - 1 := by
  unfold westDescents
  apply List.countP_le_length.trans
  rw [List.length_zipWith, List.length_tail]
  exact min_le_right _ _

private theorem desc_cons_cons (a b : ℕ) (l : List ℕ) :
    westDescents (a :: b :: l) = westDescents (b :: l) + (if b < a then 1 else 0) := by
  simp only [westDescents, tail_cons, zipWith_cons_cons, countP_cons, id_eq, decide_eq_true_eq]

private theorem desc_map_prepend_aux (a b m : ℕ) (l : List ℕ) :
    (((permutations'Aux m (b :: l)).tail.map (fun w => a :: w)).map westDescents) =
      (((permutations'Aux m (b :: l)).tail.map westDescents).map
        (fun d => d + (if b < a then 1 else 0))) := by
  simp only [map_map]
  apply map_congr_left
  intro w hw
  obtain ⟨r, _, rfl⟩ := mem_map.mp hw
  exact desc_cons_cons a b r

/-- The non-leading insertions give one unchanged copy for the final position
and for each old descent. Every other interior position adds a descent. -/
private theorem desc_insert_tail {m : ℕ} (w : List ℕ) (hne : w ≠ [])
    (hmax : ∀ a ∈ w, a < m) :
    ((permutations'Aux m w).tail.map westDescents).Perm
      (replicate (westDescents w + 1) (westDescents w) ++
        replicate (w.length - (westDescents w + 1)) (westDescents w + 1)) := by
  induction w with
  | nil => exact (hne rfl).elim
  | cons a w ih =>
    have ha : a < m := hmax a (mem_cons_self ..)
    cases w with
    | nil => simp [westDescents, show ¬m < a by omega]
    | cons b l =>
      have hb : b < m := hmax b (by simp)
      have h := ih (by simp) (fun c hc => hmax c (mem_cons_of_mem _ hc))
      let d := westDescents (b :: l)
      let len := (b :: l).length
      have hbound : d + 1 ≤ len := by
        have hbnd := desc_le (b :: l)
        simp only [length_cons] at hbnd ⊢
        dsimp [d, len]
        omega
      have hwhole :
          ((permutations'Aux m (a :: b :: l)).tail.map westDescents) =
            (d+1) :: (((permutations'Aux m (b :: l)).tail.map (fun w => a :: w)).map
              westDescents) := by
        change westDescents (a::m::b::l) :: _ = _
        rw [desc_cons_cons, desc_cons_cons]
        simp [show ¬m < a by omega, hb, d]
      rw [hwhole, desc_map_prepend_aux, desc_cons_cons]
      have hmap := h.map (fun e => e + (if b < a then 1 else 0))
      simp only [map_append, map_replicate] at hmap
      change ((d + 1) :: _) ~ _
      by_cases hba : b < a
      · have he : (a::b::l).length - (d + 1 + 1) = len - (d + 1) := by
          dsimp [len]; omega
        simp only [hba, ↓reduceIte] at hmap ⊢
        change _ ~ replicate (d + 1 + 1) (d + 1) ++
          replicate ((a::b::l).length - (d+1+1)) (d+1+1)
        rw [he, replicate_succ, cons_append]
        exact hmap.cons _
      · simp only [hba, ↓reduceIte, Nat.add_zero] at hmap ⊢
        have he : (a::b::l).length - (d + 1) = len - (d + 1) + 1 := by
          dsimp [len] at hbound ⊢
          omega
        change _ ~ replicate (d+1) d ++ replicate ((a::b::l).length - (d+1)) (d+1)
        rw [he, replicate_succ]
        exact (hmap.cons _).trans perm_middle.symm

private theorem desc_insert {m : ℕ} (w : List ℕ) (hne : w ≠ [])
    (hmax : ∀ a ∈ w, a < m) :
    ((permutations'Aux m w).map westDescents).Perm
      (replicate (westDescents w + 1) (westDescents w) ++
        replicate (w.length - westDescents w) (westDescents w + 1)) := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons a l =>
    have ha : a < m := hmax a (mem_cons_self ..)
    have h := desc_insert_tail (a::l) hne hmax
    have hd := desc_le (a::l)
    have he : (a::l).length - westDescents (a::l) =
        ((a::l).length - (westDescents (a::l) + 1)) + 1 := by
      simp only [length_cons] at hd ⊢
      omega
    change westDescents (m::a::l) :: _ ~ _
    rw [desc_cons_cons, ite_eq_left ha, he, replicate_succ]
    exact (h.cons _).trans perm_middle.symm

private def countD (d : ℕ) (l : List (List ℕ)) : ℕ :=
  l.countP fun w => decide (westDescents w = d)

private theorem countD_insert_max {m : ℕ} (w : List ℕ) (hne : w ≠ [])
    (hmax : ∀ a ∈ w, a < m) (d : ℕ) :
    countD d (permutations'Aux m w) =
      (if westDescents w = d then d+1 else 0) +
        (if westDescents w + 1 = d then w.length + 1 - d else 0) := by
  have h := (desc_insert w hne hmax).countP_eq (fun e => decide (e = d))
  rw [countP_map, countP_append] at h
  simp only [countP_replicate] at h
  unfold countD
  simp only [Function.comp_def, decide_eq_true_eq] at h
  rw [h]
  by_cases h0 : westDescents w = d
  · subst d
    simp
  · by_cases h1 : westDescents w + 1 = d
    · subst d
      simp
    · simp [h0, h1]

private theorem sum_map_flag {α : Type*} (l : List α) (P : α → Prop)
    [DecidablePred P] (c : ℕ) :
    (l.map (fun x => if P x then c else 0)).sum =
      c * l.countP (fun x => decide (P x)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : P x
    · simp [hx, ih, Nat.mul_add, Nat.add_comm]
    · simp [hx, ih]

private theorem countD_perm_step (n d : ℕ) (hn : 0 < n) :
    countD d (westPermutations (n+1)) =
      (d+1) * countD d (westPermutations n) +
        if d = 0 then 0 else (n+1-d) * countD (d-1) (westPermutations n) := by
  have hperm : (range' 1 (n+1)).Perm ((n+1) :: range' 1 n) := by
    rw [range'_concat, Nat.one_mul, Nat.add_comm 1 n]
    exact perm_append_singleton _ _
  have he := hperm.permutations'.countP_eq (fun w => decide (westDescents w = d))
  change countD d (westPermutations (n+1)) = countD d (((n+1)::range' 1 n).permutations') at he
  rw [he]
  change countP (fun w => decide (westDescents w = d))
    ((westPermutations n).flatMap (permutations'Aux (n+1))) = _
  rw [countP_flatMap]
  have hmapped : ((westPermutations n).map
      (countP (fun w => decide (westDescents w = d)) ∘ permutations'Aux (n+1))) =
      (westPermutations n).map (fun w => (if westDescents w = d then d+1 else 0) +
        (if westDescents w + 1 = d then n+1-d else 0)) := by
    apply map_congr_left
    intro w hw
    have hp := mem_westPermutations.mp hw
    have hlen : w.length = n := hp.length_eq.trans (by simp)
    have hne : w ≠ [] := by
      intro e
      simp [e] at hlen
      omega
    have hmax : ∀ a ∈ w, a < n+1 := by
      intro a ha
      have h := (mem_range'_1.mp (hp.mem_iff.mp ha)).2
      omega
    change countD d (permutations'Aux (n+1) w) = _
    rw [countD_insert_max w hne hmax d, hlen]
  rw [hmapped, List.sum_map_add, sum_map_flag, sum_map_flag]
  change _ + ((n+1-d) *
    (westPermutations n).countP (fun w => decide (westDescents w + 1 = d))) = _
  by_cases h0 : d = 0
  · subst d
    simp [countD]
  · simp only [h0, ↓reduceIte, countD]
    congr 3
    funext w
    have hiff : westDescents w + 1 = d ↔ westDescents w = d-1 := by omega
    simp only [hiff]

private theorem countD_of_ge {n d : ℕ} (hn : 0 < n) (hd : n ≤ d) :
    countD d (westPermutations n) = 0 := by
  apply countP_eq_zero.mpr
  intro w hw
  have hlen : w.length = n := (mem_westPermutations.mp hw).length_eq.trans (by simp)
  have hb := desc_le w
  simp only [decide_eq_true_eq]
  omega

private theorem eulerian_countD (n d : ℕ) :
    countD d (westPermutations n) = (eulerianCoeffs n).getD d 0 := by
  induction n generalizing d with
  | zero =>
    change countD d [[]] = ([1] : List ℕ).getD d 0
    cases d <;> simp [countD, westDescents]
  | succ n ih =>
    cases n with
    | zero =>
      change countD d [[1]] = ([1] : List ℕ).getD d 0
      cases d <;> simp [countD, westDescents]
    | succ n =>
      by_cases hd : d < n+2
      · rw [countD_perm_step (n+1) d (by omega), eulerianCoeffs_step hd, ih, ih]
      · rw [countD_of_ge (by omega) (by omega),
          List.getD_eq_default _ _ (by rw [eulerianCoeffs_length]; omega)]

/-- The indexed recurrence used for the sign certificates computes the actual
Eulerian descent polynomial, including the empty-permutation convention. -/
theorem eulerianDescentPoly_eq_eulerianPoly (n : ℕ) :
    eulerianDescentPoly n = eulerianPoly n := by
  ext d
  rw [eulerianDescentPoly_coeff, coeff_eulerianPoly]
  exact_mod_cast eulerian_countD n d

#print axioms eulerianDescentPoly_eq_eulerianPoly

end KiwiLean.Wave56_7

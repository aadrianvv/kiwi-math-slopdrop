import KiwiLean.WestDiagonal.WestTopPassCriterion
import KiwiLean.WestDiagonal.WestFlushShape
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace KiwiLean.Wave56_7
open Polynomial

theorem westKeep_eq_self_of_ge (b : ℕ) (l : List ℕ) (h : ∀ a ∈ l, b ≤ a) :
    westKeep b l = l := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    rw [westKeep_cons_of_le (h a (by simp)), ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))]

theorem highPrefix_one_split {n : ℕ} (l r : List ℕ)
    (h : (l ++ 1 :: r).Perm (List.range' 1 n)) : highPrefix 1 (l ++ 1 :: r) = l := by
  have H := List.nodup_append'.mp (h.nodup_iff.mpr List.nodup_range')
  have hL : 1 ∉ l := fun he => H.2.2 he (by simp)
  rw [highPrefix_split l r hL]
  apply westKeep_eq_self_of_ge
  intro a ha
  have E := List.mem_range'_1.mp (h.mem_iff.mp (List.mem_append_left _ ha))
  exact E.1

theorem stableEnd_range_prefix_last {n : ℕ} (l : List ℕ) (hN : (l ++ [1]).Perm (List.range' 1 n))
    (hn : 2 ≤ n) : StableEnd l ↔ ∃ p, l = p ++ [n] := by
  have hM : n ∈ l := by
    have H' : n ∈ List.range' 1 n := List.mem_range'_1.mpr ⟨by omega,by omega⟩
    have H := hN.mem_iff.mpr H'
    simpa [show n ≠ 1 by omega] using H
  have hB (a : ℕ) (ha : a ∈ l) : a ≤ n := by
    have H := List.mem_range'_1.mp (hN.mem_iff.mp (List.mem_append_left _ ha))
    omega
  constructor
  · intro h
    obtain ⟨a,hl,hm⟩ := stable_last_max h
    have he : a ∈ l := by
      obtain ⟨z,hz⟩ := List.getLast?_eq_some_iff.mp hl
      simp [hz]
    have hn' : a = n := le_antisymm (hB _ he) (hm _ hM)
    exact List.getLast?_eq_some_iff.mp (hn' ▸ hl)
  · rintro ⟨p,hp⟩
    exact stable_of_last_max (List.nodup_append'.mp (hN.nodup_iff.mpr List.nodup_range')).1
      (List.getLast?_eq_some_iff.mpr ⟨p,hp⟩) hB

/-- At the n−2 cutoff the only excluded permutations end in n,1. -/
theorem west_outer_failure_iff {n : ℕ} (hn : 3 ≤ n) {w : List ℕ}
    (h : w.Perm (List.range' 1 n)) :
    (westStackSort^[n-2]) w ≠ List.range' 1 n ↔ ∃ u, w = u ++ [n,1] := by
  classical
  have hN := h.nodup_iff.mpr List.nodup_range'
  rw [ne_eq,exact_west_sort_prefixes h]
  push Not
  constructor
  · rintro ⟨b,hb,hS⟩
    have H₁ := hS.length_gt (highPrefix_nodup b hN)
    have H₂ := highPrefix_length_range h b
    have hb' := List.mem_range'_1.mp (h.mem_iff.mp hb)
    have hB : b = 1 := by omega
    subst b
    obtain ⟨l,r,hW⟩ := List.append_of_mem hb
    have hperm : (l ++ 1 :: r).Perm (List.range' 1 n) := hW ▸ h
    rw [hW,highPrefix_one_split l r hperm] at hS H₁ H₂
    have hLen := hperm.length_eq
    simp only [List.length_append,List.length_cons,List.length_range'] at hLen
    have hR : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst r
    have hNl := (List.nodup_append'.mp (hperm.nodup_iff.mpr List.nodup_range')).1
    have hST := (preFlushSurvives_tight (by omega) hNl (by omega)).mp hS
    obtain ⟨u,hu⟩ := (stableEnd_range_prefix_last l hperm (by omega)).mp hST
    exact ⟨u,by rw [hW,hu]; simp [List.append_assoc]⟩
  · rintro ⟨u,hW⟩
    let l := u ++ [n]
    have hW' : w = l ++ [1] := by simpa [l,List.append_assoc] using hW
    have hperm : (l ++ [1]).Perm (List.range' 1 n) := hW' ▸ h
    have hL := hperm.length_eq
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_range'] at hL
    have hNl := (List.nodup_append'.mp (hperm.nodup_iff.mpr List.nodup_range')).1
    refine ⟨1,by rw [hW]; simp,?_⟩
    rw [hW',highPrefix_one_split l [] hperm]
    exact (preFlushSurvives_tight (by omega) hNl (by omega)).mpr
      ((stableEnd_range_prefix_last l hperm (by omega)).mpr ⟨u,rfl⟩)

theorem westDescents_step (a b : ℕ) (l : List ℕ) :
    westDescents (a :: b :: l) = westDescents (b :: l) + (if b < a then 1 else 0) := by
  simp only [westDescents,List.tail_cons,List.zipWith_cons_cons,List.countP_cons,id_eq,decide_eq_true_eq]

theorem westDescents_append_peak (l : List ℕ) {a b : ℕ} (h : ∀ x ∈ l, x ≤ a) (hab : b < a) :
    westDescents (l ++ [a,b]) = westDescents l + 1 := by
  induction l with
  | nil => simp [westDescents,hab]
  | cons x r ih =>
    cases r with
    | nil =>
      have hx := h x (by simp)
      simp [westDescents,hab,not_lt_of_ge hx]
    | cons y s =>
      simp only [List.cons_append]
      rw [westDescents_step]
      have H := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
      change westDescents (y :: (s ++ [a,b])) = _ at H
      rw [H,westDescents_step]
      omega

theorem westDescents_map_mono (f : ℕ → ℕ) (hf : StrictMono f) (w : List ℕ) :
    westDescents (w.map f) = westDescents w := by
  induction w with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil => rfl
    | cons b s =>
      simp only [List.map_cons]
      rw [westDescents_step,westDescents_step,← List.map_cons,ih]
      simp [hf.lt_iff_lt]

#print axioms west_outer_failure_iff
end KiwiLean.Wave56_7

module

public import KiwiLean.Wave36_4Support.Wave36_4ActualInsertion
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace KiwiLean.Wave36_4

theorem increasing_length_bound {n : ℕ} {σ : Equiv.Perm (Fin n)} {p : List (Fin n)}
    (hp : Increasing σ p) : p.length ≤ n := by
  have H := Finset.card_le_univ p.toFinset
  simpa [List.toFinset_card_of_nodup (show p.Nodup from hp.1.imp (fun h => h.ne))] using H

noncomputable def attainableLengths {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset ℕ := by
  classical
  exact (Finset.range (n+1)).filter (fun l => ∃ p, Increasing σ p ∧ p.length=l)

theorem attainableLengths_nonempty {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (attainableLengths σ).Nonempty := by
  classical
  refine ⟨0,?_⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_range.mpr (by omega),⟨[],by simp [Increasing],rfl⟩⟩

noncomputable def lengthLIS {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (attainableLengths σ).max' (attainableLengths_nonempty σ)

theorem lengthLIS_bound {n : ℕ} (σ : Equiv.Perm (Fin n)) {p : List (Fin n)}
    (hp : Increasing σ p) : p.length ≤ lengthLIS σ := by
  classical
  have H := increasing_length_bound hp
  apply Finset.le_max'
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_range.mpr (by omega),⟨p,hp,rfl⟩⟩

theorem lengthLIS_attained {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ p, IsLIS σ p ∧ p.length = lengthLIS σ := by
  classical
  obtain ⟨_,p,hp,hl⟩ := Finset.mem_filter.mp (Finset.max'_mem _ (attainableLengths_nonempty σ))
  refine ⟨p,⟨hp,?_⟩,hl⟩
  intro t ht
  rw [hl]
  exact lengthLIS_bound σ ht

theorem candidate_exists {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    ∃ i, FirstCandidate σ i := by
  obtain ⟨p,hp,hpl⟩ := lengthLIS_attained σ
  cases p with
  | nil =>
    have H := hp.2 [0] (by simp [Increasing])
    simp at H
  | cons i p => exact ⟨i,p,hp⟩

noncomputable def candidateFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (FirstCandidate σ)

theorem candidateFinset_nonempty {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    (candidateFinset σ).Nonempty := by
  classical
  obtain ⟨i,hi⟩ := candidate_exists σ
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

noncomputable def rightmost {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) : Fin n :=
  (candidateFinset σ).max' (candidateFinset_nonempty σ)

theorem rightmost_candidate {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    FirstCandidate σ (rightmost σ) := by
  classical
  exact (Finset.mem_filter.mp (Finset.max'_mem _ (candidateFinset_nonempty σ))).2

theorem rightmost_max {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) {i : Fin n}
    (hi : FirstCandidate σ i) : i ≤ rightmost σ := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)

theorem lengthLIS_insert_minimum {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (k : Fin (n+1)) :
    lengthLIS (insertMinimum k σ) = lengthLIS σ + if k ≤ (rightmost σ).castSucc then 1 else 0 := by
  have hI := actual_insertion_increment k σ (rightmost σ) (rightmost_candidate σ)
    (fun _ hi => rightmost_max σ hi) (lengthLIS σ) (lengthLIS_attained σ)
  obtain ⟨p,hp,hpl⟩ := lengthLIS_attained σ
  have hInc : Increasing (insertMinimum k σ) (p.map k.succAbove) := by
    refine increasing_iff_pairwise.mpr ?_
    rw [List.pairwise_map]
    exact (increasing_iff_pairwise.mp hp.1).imp (fun {a b} h =>
      by simpa using (insertionRelation_actual k σ (some a) (some b)).mp h)
  have hlo := lengthLIS_bound (insertMinimum k σ) hInc
  rw [List.length_map,hpl] at hlo
  obtain ⟨t,ht,htl⟩ := lengthLIS_attained (insertMinimum k σ)
  let e := finSuccEquiv' k
  have hT : (t.map e).Pairwise (insertionRelation (pointLT σ) (fun i => k ≤ i.castSucc)) := by
    rw [List.pairwise_map]
    exact (increasing_iff_pairwise.mp ht.1).imp (fun {a b} hab => by
      apply (insertionRelation_actual k σ _ _).mpr
      simpa [e] using hab)
  have hhi := ((insertion_increment_iff (pointLT σ) (fun i => k ≤ i.castSucc)
    (lengthLIS σ) (fun _ hp => lengthLIS_bound σ (increasing_iff_pairwise.mpr hp))).1 _ hT)
  rw [List.length_map,htl] at hhi
  by_cases hk : k ≤ (rightmost σ).castSucc
  · rw [ite_eq_left hk]
    obtain ⟨u,hu,hlen⟩ := hI.mpr hk
    have H := lengthLIS_bound (insertMinimum k σ) hu
    omega
  · rw [ite_eq_right hk]
    have hn : ¬ lengthLIS σ < lengthLIS (insertMinimum k σ) := by
      intro h
      exact hk (hI.mp ⟨t,ht.1,htl.symm ▸ h⟩)
    omega

#print axioms lengthLIS_insert_minimum
end KiwiLean.Wave36_4

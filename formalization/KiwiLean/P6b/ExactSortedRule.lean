import KiwiLean.P6b.ExactSortedScores

/-! The two least sizes are entries zero and one in the sorted vector.
The offset, admissibility and both scores are then deterministic. -/
namespace KiwiLean.P6b.Exact
open Finset
noncomputable section

variable {k n : ℕ} {p : ℝ} {m : Fin k → ℕ} {z : ℝ × ℝ}

def leastIndex (hk : 2 ≤ k) : Fin k := ⟨0,by omega⟩
def secondIndex (hk : 2 ≤ k) : Fin k := ⟨1,hk⟩

theorem sorted_least_pair (hk : 2 ≤ k) (hm : Monotone m) :
    secondIndex hk ≠ leastIndex hk ∧ m (leastIndex hk) ≤ m (secondIndex hk) ∧
    LeastPair m (m (secondIndex hk)) (m (leastIndex hk)) := by
  have ha (a : Fin k) : leastIndex hk ≤ a := Fin.le_def.mpr (Nat.zero_le _)
  refine ⟨fun h ↦ (show (1:ℕ) ≠ 0 by decide) (congrArg Fin.val h),hm (ha _),?_⟩
  intro a b hab
  refine ⟨le_min (hm (ha a)) (hm (ha b)),?_⟩
  have hh : 1 ≤ a.val ∨ 1 ≤ b.val := by omega
  rcases hh with hh|hh
  · exact (hm (show secondIndex hk ≤ a from Fin.le_def.mpr hh)).trans (le_max_left _ _)
  · exact (hm (show secondIndex hk ≤ b from Fin.le_def.mpr hh)).trans (le_max_right _ _)

def admissibleSizes (hk : 2 ≤ k) (m : Fin k → ℕ) (p : ℝ) (n : ℕ) : Prop :=
  if crossCount m ≤ targetEdges p n then
    ∃ i, targetEdges p n - crossCount m + 1 ≤ m i
  else crossCount m - targetEdges p n ≤ m (leastIndex hk)

def pairedScore (hk : 2 ≤ k) (m : Fin k → ℕ) (p : ℝ) (n : ℕ) : ℝ × ℝ :=
  if crossCount m ≤ targetEdges p n then
    let h := targetEdges p n - crossCount m
    (layerBase m/((h:ℝ)+1),((h:ℝ)+1)*chainBase m n)
  else
    let d := crossCount m - targetEdges p n
    let s := m (secondIndex hk)
    let t := m (leastIndex hk)
    (layerBase m*(1+starGain s t d),chainBase m n*(1-violation s t d))

theorem sorted_rule (hk : 2 ≤ k) (hm : Monotone m) :
    ScoreEntry m p n z ↔ (∀ i, 0 < m i) ∧ (∑ i, m i) = n ∧
      admissibleSizes hk m p n ∧ z = pairedScore hk m p n := by
  obtain ⟨h₁,h₂,h₃⟩ := sorted_least_pair hk hm
  by_cases hh : crossCount m ≤ targetEdges p n
  · simp only [admissibleSizes,pairedScore,ite_eq_left hh]
    constructor
    · rintro ⟨hp,hs,⟨i,r,hi,he,hz⟩|⟨_,_,_,_,_,_,_,_,_,_⟩⟩
      · have hr : targetEdges p n - crossCount m = r := by omega
        rw [hr]
        exact ⟨hp,hs,⟨i,hi⟩,hz⟩
      · omega
    · rintro ⟨hp,hs,⟨i,hi⟩,hz⟩
      exact ⟨hp,hs,.inl ⟨i,_,hi,Nat.add_sub_of_le hh,hz⟩⟩
  · simp only [admissibleSizes,pairedScore,ite_eq_right hh]
    constructor
    · rintro ⟨hp,hs,⟨_,_,_,_,_⟩|⟨a,b,d,hab,hba,hpair,_,ht,_,hz⟩⟩
      · omega
      obtain ⟨ha,hb⟩ := least_pair_unique hab hba hpair h₁ h₂ h₃
      have hd : crossCount m - targetEdges p n = d := by omega
      rw [hd,← ha,← hb]
      exact ⟨hp,hs,ht,hz⟩
    · rintro ⟨hp,hs,ht,hz⟩
      exact ⟨hp,hs,.inr ⟨_,_,crossCount m - targetEdges p n,h₁,h₂,h₃,
        by omega,ht,by omega,hz⟩⟩

theorem sorted_score_count (hk : 2 ≤ k) (p : ℝ) (n : ℕ) :
    (sortedScores k p n).Finite ∧ (sortedScores k p n).ncard ≤ (n+1)^k := by
  let f (s : Fin k → Fin (n+1)) := pairedScore hk (fun i ↦ (s i).val) p n
  have hsub : sortedScores k p n ⊆ Set.range f := by
    rintro z ⟨m,hm,h⟩
    obtain ⟨_,hs,_,hz⟩ := (sorted_rule hk hm).mp h
    have hl (i : Fin k) : m i ≤ n :=
      (single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans_eq hs
    exact ⟨fun i ↦ ⟨m i,Nat.lt_succ_of_le (hl i)⟩,hz.symm⟩
  refine ⟨(Set.finite_range f).subset hsub,?_⟩
  refine (Set.ncard_le_ncard hsub (Set.finite_range f)).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le (Set.finite_univ)).trans ?_
  rw [Set.ncard_univ,Nat.card_fun,Nat.card_fin,Nat.card_fin]

#print axioms sorted_rule
#print axioms sorted_score_count
end
end KiwiLean.P6b.Exact

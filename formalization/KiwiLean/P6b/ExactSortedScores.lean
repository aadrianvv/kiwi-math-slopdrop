import KiwiLean.P6b.ExactScoreCount

/-! A single sorted positive size list suffices for both objectives.
Score coordinates are optimized separately, with all ties allowed. -/
namespace KiwiLean.P6b.Exact
open Finset
noncomputable section

variable {k n : ℕ} {p : ℝ} {m : Fin k → ℕ} {z : ℝ × ℝ}

def ScoreEntry (m : Fin k → ℕ) (p : ℝ) (n : ℕ) (z : ℝ × ℝ) : Prop :=
  (∀ a, 0 < m a) ∧ (∑ a, m a) = n ∧
   ((∃ (i : Fin k) (h : ℕ), h+1 ≤ m i ∧ crossCount m + h = targetEdges p n ∧
       z = (layerBase m/((h:ℝ)+1),((h:ℝ)+1)*chainBase m n)) ∨
    ∃ (a b : Fin k) (d : ℕ), a ≠ b ∧ m b ≤ m a ∧ LeastPair m (m a) (m b) ∧
       1 ≤ d ∧ d ≤ m b ∧ crossCount m = targetEdges p n + d ∧
       z = (layerBase m*(1+starGain (m a) (m b) d),
         chainBase m n*(1-violation (m a) (m b) d)))

def sortedScores (k : ℕ) (p : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  {z | ∃ m : Fin k → ℕ, Monotone m ∧ ScoreEntry m p n z}

theorem ScoreEntry.reindex (h : ScoreEntry m p n z) (e : Equiv.Perm (Fin k)) :
    ScoreEntry (m ∘ e) p n z := by
  obtain ⟨hm,hs,h⟩ := h
  have he (i) : (m ∘ e) (e.symm i) = m i := by simp
  have hsum : ∑ i, (m ∘ e) i = ∑ i, m i := Equiv.sum_comp e m
  have hc : crossCount (m ∘ e) = crossCount m := by
    have hh : ∑ i, ((m ∘ e) i)^2 = ∑ i, (m i)^2 := Equiv.sum_comp e (fun i ↦ (m i)^2)
    rw [crossCount,crossCount,hsum,hh]
  have hl : layerBase (m ∘ e) = layerBase m :=
    Equiv.prod_comp e (fun i ↦ ((m i).factorial:ℝ))
  have hb : chainBase (m ∘ e) n = chainBase m n :=
    congrArg (fun y : ℝ ↦ (n.factorial:ℝ)/y) hl
  refine ⟨fun i ↦ hm (e i),hsum.trans hs,?_⟩
  rcases h with ⟨i,r,hi,hr,rfl⟩ | ⟨a,b,d,hab,hs',hp,hd,ht,hd',rfl⟩
  · refine .inl ⟨e.symm i,r,by rwa [he],by rwa [hc],?_⟩
    rw [hl,hb]
  · refine .inr ⟨e.symm a,e.symm b,d,e.symm.injective.ne hab,by rwa [he,he],?_,
      hd,by rwa [he],by rwa [hc],?_⟩
    · rw [he,he]
      exact fun i j hij ↦ hp (e i) (e j) (e.injective.ne hij)
    · rw [he,he,hl,hb]

theorem ScoreEntry.sorted (h : ScoreEntry m p n z) : z ∈ sortedScores k p n :=
  ⟨m ∘ Tuple.sort m,Tuple.monotone_sort m,h.reindex _⟩

theorem ScoreEntry.membership (h : ScoreEntry m p n z) :
    z.1 ∈ maximumScores k p n ∧ z.2 ∈ minimumScores k p n := by
  obtain ⟨hm,hs,h⟩ := h
  rcases h with ⟨i,r,hi,hr,rfl⟩ | ⟨a,b,d,hab,hs',hp,hd,ht,hd',rfl⟩
  · refine ⟨⟨m,hm,hs,.inl ⟨i,r,hi,hr,rfl⟩⟩,?_⟩
    by_cases hz : r = 0
    · subst r
      exact .inl ⟨m,hm,hs,.inl ⟨hr,by simp⟩⟩
    · exact .inr ⟨m,i,r,hm,hs,Nat.pos_of_ne_zero hz,hi,hr,rfl⟩
  · exact ⟨⟨m,hm,hs,.inr ⟨a,b,d,hab,hs',hp,hd,ht,hd',rfl⟩⟩,
      .inl ⟨m,hm,hs,.inr ⟨a,b,d,hab,hs',hp,hd,ht,hd',rfl⟩⟩⟩

theorem sorted_maximum (k : ℕ) (p : ℝ) (n : ℕ) :
    Prod.fst '' sortedScores k p n = maximumScores k p n := by
  ext x
  constructor
  · rintro ⟨z,⟨_,_,h⟩,rfl⟩
    exact h.membership.1
  · rintro ⟨m,hm,hs,h⟩
    rcases h with ⟨i,r,hi,hr,rfl⟩ | ⟨a,b,d,hab,hs',hp,hd,ht,hd',rfl⟩
    · exact ⟨_,ScoreEntry.sorted (m := m) ⟨hm,hs,.inl ⟨i,r,hi,hr,rfl⟩⟩,rfl⟩
    · exact ⟨_,ScoreEntry.sorted (m := m)
        ⟨hm,hs,.inr ⟨a,b,d,hab,hs',hp,hd,ht,hd',rfl⟩⟩,rfl⟩

theorem sorted_minimum (hk : 1 ≤ k) (p : ℝ) (n : ℕ) :
    Prod.snd '' sortedScores k p n = minimumScores k p n := by
  ext x
  constructor
  · rintro ⟨z,⟨_,_,h⟩,rfl⟩
    exact h.membership.2
  · rintro (⟨m,hm,hs,h⟩|⟨m,i,r,hm,hs,_,hi,hr,rfl⟩)
    · rcases h with ⟨he,rfl⟩|⟨a,b,d,hab,hs',hp,hd,ht,hd',rfl⟩
      · let i : Fin k := ⟨0,hk⟩
        exact ⟨_,ScoreEntry.sorted (m := m) ⟨hm,hs,.inl ⟨i,0,hm i,he,rfl⟩⟩,by simp⟩
      · exact ⟨_,ScoreEntry.sorted (m := m)
          ⟨hm,hs,.inr ⟨a,b,d,hab,hs',hp,hd,ht,hd',rfl⟩⟩,rfl⟩
    · exact ⟨_,ScoreEntry.sorted (m := m) ⟨hm,hs,.inl ⟨i,r,hi,hr,rfl⟩⟩,rfl⟩

#print axioms ScoreEntry.reindex
#print axioms sorted_maximum
#print axioms sorted_minimum
end
end KiwiLean.P6b.Exact

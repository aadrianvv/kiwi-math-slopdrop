module

public import KiwiLean.AuditC3SplitValue

/-! Realizing and evaluating the comparison tests of an actual graph vertex. -/

@[expose] public section
namespace KiwiLean.AuditC3

open Finset SimpleGraph

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Comparisons required for the center to win in the closed neighborhood of its core neighbor. -/
def neighborTest (v : V) (u : coreNeighbors G v) : Finset V :=
  insert u.val ((G.neighborFinset u.val).erase v)

theorem mem_neighborTest {v : V} (u : coreNeighbors G v) {z : V} :
    z ∈ neighborTest G v u ↔ (z = u.val ∨ G.Adj u.val z) ∧ z ≠ v := by
  have huv : u.val ≠ v := ((mem_coreNeighbors G).mp u.prop).1.ne.symm
  simp only [neighborTest, mem_insert, mem_erase, mem_neighborFinset]
  constructor
  · rintro (rfl | ⟨hne, hadj⟩)
    · exact ⟨Or.inl rfl, huv⟩
    · exact ⟨Or.inr hadj, hne⟩
  · rintro ⟨rfl | hadj, hne⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hne, hadj⟩

theorem card_neighborTest (v : V) (u : coreNeighbors G v) :
    (neighborTest G v u).card = G.degree u.val := by
  have hv : v ∈ G.neighborFinset u.val := by
    simpa only [mem_neighborFinset] using ((mem_coreNeighbors G).mp u.prop).1.symm
  rw [neighborTest, card_insert_of_notMem, card_erase_of_mem hv, card_neighborFinset_eq_degree]
  · have h := ((mem_coreNeighbors G).mp u.prop).2
    omega
  · simp

private abbrev Comparison (v : V) := (leafNeighbors G v) ⊕ Σ u : coreNeighbors G v, neighborTest G v u

private def ownComparison (v : V) (u : coreNeighbors G v) : neighborTest G v u :=
  ⟨u.val, mem_insert_self ..⟩

private def comparisonSource (v : V) : Comparison G v → V
  | Sum.inl l => l.val
  | Sum.inr ⟨_,z⟩ => z.val

private def ownFeature (v : V) :
    (leafNeighbors G v) ⊕ (coreNeighbors G v) → Comparison G v
  | Sum.inl l => Sum.inl l
  | Sum.inr u => Sum.inr ⟨u,ownComparison G v u⟩

private noncomputable def comparisonTest (v : V) :
    Option ((leafNeighbors G v) ⊕ (coreNeighbors G v)) → Finset (Comparison G v)
  | none => univ.image (ownFeature G v)
  | some (Sum.inl l) => {Sum.inl l}
  | some (Sum.inr u) => univ.image (fun z : neighborTest G v u => Sum.inr ⟨u,z⟩)

private theorem ownSource_injective (v : V) :
    Function.Injective (comparisonSource G v ∘ ownFeature G v) := by
  rintro (l | u) (l' | u') h
  · exact congrArg Sum.inl (Subtype.ext h)
  · change l.val = u'.val at h
    have hd := ((mem_leafNeighbors G).mp l.prop).2
    have he := ((mem_coreNeighbors G).mp u'.prop).2
    rw [h] at hd
    omega
  · change u.val = l'.val at h
    have hd := ((mem_coreNeighbors G).mp u.prop).2
    have he := ((mem_leafNeighbors G).mp l'.prop).2
    rw [h] at hd
    omega
  · exact congrArg Sum.inr (Subtype.ext h)

private theorem comparisonTest_injOn (v : V) (i : Option
    ((leafNeighbors G v) ⊕ (coreNeighbors G v))) :
    Set.InjOn (comparisonSource G v) (comparisonTest G v i) := by
  classical
  cases i with
  | none =>
    intro a ha b hb h
    obtain ⟨a', _, rfl⟩ := mem_image.mp ha
    obtain ⟨b', _, rfl⟩ := mem_image.mp hb
    exact congrArg (ownFeature G v) (ownSource_injective G v h)
  | some i =>
    cases i with
    | inl l =>
      intro a ha b hb _
      exact (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm
    | inr u =>
      intro a ha b hb h
      obtain ⟨a', _, rfl⟩ := mem_image.mp ha
      obtain ⟨b', _, rfl⟩ := mem_image.mp hb
      exact congrArg (fun z : neighborTest G v u => (Sum.inr ⟨u,z⟩ : Comparison G v)) (Subtype.ext h)

private theorem comparisonTest_iff (v : V) (w : Comparison G v → Bool) :
    (∃ i, ∀ a ∈ comparisonTest G v i, w a = true) ↔ splitWin (ownComparison G v) w := by
  classical
  have hown : (∀ a ∈ comparisonTest G v none, w a = true) ↔
      (∀ l : leafNeighbors G v, w (Sum.inl l) = true) ∧
        (∀ i : coreNeighbors G v, w (Sum.inr ⟨i,ownComparison G v i⟩) = true) := by
    simp only [comparisonTest, forall_mem_image, mem_univ, true_implies, Sum.forall, ownFeature]
  have hleaf (l : leafNeighbors G v) :
      (∀ a ∈ comparisonTest G v (some (Sum.inl l)), w a = true) ↔ w (Sum.inl l) = true := by
    simp [comparisonTest]
  have hcore (i : coreNeighbors G v) :
      (∀ a ∈ comparisonTest G v (some (Sum.inr i)), w a = true) ↔
        ∀ z : neighborTest G v i, w (Sum.inr ⟨i,z⟩) = true := by
    simp only [comparisonTest, forall_mem_image, mem_univ, true_implies]
  unfold splitWin
  constructor
  · rintro ⟨i, hi⟩
    rcases i with _ | (l | n)
    · exact Or.inr (Or.inr (hown.mp hi))
    · exact Or.inl ⟨l, (hleaf l).mp hi⟩
    · exact Or.inr (Or.inl ⟨n, (hcore n).mp hi⟩)
  · rintro (⟨l, hl⟩ | ⟨n, hn⟩ | h)
    · exact ⟨some (Sum.inl l), (hleaf l).mpr hl⟩
    · exact ⟨some (Sum.inr n), (hcore n).mpr hn⟩
    · exact ⟨none, hown.mpr h⟩

private theorem chosenByFlags_split (v : V) (w : V → Bool) :
    chosenByFlags G v w ↔ splitWin (ownComparison G v) (w ∘ comparisonSource G v) := by
  have hleaf (l : leafNeighbors G v) : G.Adj v l.val ∧ G.degree l.val = 1 :=
    (mem_leafNeighbors G).mp l.prop
  have hcore (n : coreNeighbors G v) : G.Adj v n.val ∧ 2 ≤ G.degree n.val :=
    (mem_coreNeighbors G).mp n.prop
  constructor
  · rintro ⟨u, rfl | hadj, h⟩
    · exact Or.inr (Or.inr ⟨fun l => h l.val (Or.inr (hleaf l).1) (hleaf l).1.ne.symm,
        fun n => h n.val (Or.inr (hcore n).1) (hcore n).1.ne.symm⟩)
    · by_cases hd : G.degree u = 1
      · exact Or.inl ⟨⟨u, (mem_leafNeighbors G).mpr ⟨hadj,hd⟩⟩,
          h u (Or.inl rfl) hadj.ne.symm⟩
      · have hp := hadj.degree_pos_right
        let n : coreNeighbors G v := ⟨u, (mem_coreNeighbors G).mpr ⟨hadj,by omega⟩⟩
        refine Or.inr (Or.inl ⟨n, fun z => ?_⟩)
        have hz := (mem_neighborTest G n).mp z.prop
        exact h z.val hz.1 hz.2
  · rintro (⟨l, hl⟩ | ⟨n, hn⟩ | ⟨hl, hn⟩)
    · refine ⟨l.val, Or.inr (hleaf l).1, ?_⟩
      rintro z (rfl | hz) hne
      · exact hl
      · obtain ⟨a,ha,huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp (hleaf l).2
        exact False.elim (hne ((huniq z hz).trans (huniq v (hleaf l).1.symm).symm))
    · refine ⟨n.val, Or.inr (hcore n).1, ?_⟩
      intro z hz hne
      exact hn ⟨z, (mem_neighborTest G n).mpr ⟨hz,hne⟩⟩
    · refine ⟨v, Or.inl rfl, ?_⟩
      rintro z (rfl | hz) hne
      · exact False.elim (hne rfl)
      · by_cases hd : G.degree z = 1
        · exact hl ⟨z, (mem_leafNeighbors G).mpr ⟨hz,hd⟩⟩
        · have hp := hz.degree_pos_right
          exact hn ⟨z, (mem_coreNeighbors G).mpr ⟨hz,by omega⟩⟩

/-- The exact split-comparison upper bound for a vertex of the original graph. -/
theorem chosenByFlags_prob_le (v : V) {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    bernoulliProb x (chosenByFlags G v) ≤
      1 - (1-x)^((leafNeighbors G v).card) * (∏ u : coreNeighbors G v, (1-x^(G.degree u.val))) +
      (if (leafNeighbors G v).card = 0 then x^(G.degree v) *
        (∏ u : coreNeighbors G v, (1-x^(G.degree u.val-1))) else 0) := by
  classical
  have h := bernoulliProb_union_requirements_le hx hx₁ (comparisonSource G v)
    (comparisonTest G v) (comparisonTest_injOn G v)
  have hleft : bernoulliProb x (chosenByFlags G v) =
      bernoulliProb x (fun w => ∃ i, ∀ k ∈ comparisonTest G v i, w (comparisonSource G v k) = true) :=
    bernoulliProb_congr x (fun w => (chosenByFlags_split G v w).trans
      (comparisonTest_iff G v (w ∘ comparisonSource G v)).symm)
  have hright : bernoulliProb x (fun w => ∃ i, ∀ k ∈ comparisonTest G v i, w k = true) =
      bernoulliProb x (splitWin (ownComparison G v)) :=
    bernoulliProb_congr x (comparisonTest_iff G v)
  rw [← hleft, hright, bernoulliProb_splitWin] at h
  simp only [Fintype.card_coe, card_neighborTest] at h
  by_cases hl : (leafNeighbors G v).card = 0
  · have hcount := card_coreNeighbors_add_leafNeighbors G v
    rw [hl, Nat.add_zero] at hcount
    simpa only [hl, ite_true, hcount] using h
  · simpa only [hl, ite_false] using h

end Graph

end KiwiLean.AuditC3

#print axioms KiwiLean.AuditC3.chosenByFlags_prob_le

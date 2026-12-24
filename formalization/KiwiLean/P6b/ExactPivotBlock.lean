import KiwiLean.P6b.ExactParallelMinimum

/-! The structural parallel recipe really replaces one consecutive
interval: the pivot is incomparable to exactly h chain members, and
all other members of that part lie before or after the whole block. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Deletion Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [PartialOrder V]

theorem ChainParts.pivot_count {c : V → I} {z : V} (h : ChainParts c z) :
    (neighborsFor (compGraph V)ᶜ c z (c z)).card = internalCount (compGraph V)ᶜ c := by
  let G := insideGraph (compGraph V)ᶜ c
  let T := neighborsFor (compGraph V)ᶜ c z (c z)
  have he : G.edgeFinset ⊆ T.image (fun a ↦ s(z,a)) := by
    intro e
    induction e using Sym2.ind with
    | h a b =>
      intro he
      obtain ⟨hadj,hc⟩ := insideGraph_adj.mp (G.mem_edgeFinset.mp he)
      by_cases ha : a = z
      · subst a
        exact mem_image.mpr ⟨b,mem_neighborsFor.mpr ⟨hc.symm,hadj⟩,rfl⟩
      by_cases hb : b = z
      · subst b
        exact mem_image.mpr ⟨a,mem_neighborsFor.mpr ⟨hc,hadj.symm⟩,Sym2.eq_swap⟩
      rcases h a b hc ha hb with hab|hba
      · exact (hadj.2 (.inl (lt_of_le_of_ne hab hadj.1))).elim
      · exact (hadj.2 (.inr (lt_of_le_of_ne hba hadj.1.symm))).elim
  exact le_antisymm (internal_degree _ _ _) ((card_le_card he).trans card_image_le)

theorem ParallelRecipe.pivot_block {k : ℕ} {p x : ℝ} (h : ParallelRecipe V k p x) :
    ∃ (c : V → Fin k) (z : V) (T : Finset V) (r : ℕ),
      (∀ a, 0 < sizes c a) ∧ (∀ a b, a < b → c a = c b) ∧ ChainParts c z ∧
      1 ≤ r ∧ r + 1 ≤ sizes c (c z) ∧ T.card = r ∧
      (∀ a, a ∈ T ↔ c a = c z ∧ ¬a ≤ z ∧ ¬z ≤ a) ∧
      (∀ a, c a = c z → a ≠ z → a ∉ T →
        (a < z ∧ ∀ b ∈ T, a < b) ∨ (z < a ∧ ∀ b ∈ T, b < a)) ∧
      crossCount (sizes c) + r = targetEdges p (Fintype.card V) ∧
      x = ((r:ℝ)+1) * chainBase (sizes c) (Fintype.card V) := by
  obtain ⟨c,_,r,hs,hd,hi,hr,_,he,⟨z,hz,_⟩,hx⟩ := h
  let T := neighborsFor (compGraph V)ᶜ c z (c z)
  have ht : T.card = r := hz.pivot_count.trans hi
  have hm (a) : a ∈ T ↔ c a = c z ∧ ¬a ≤ z ∧ ¬z ≤ a := by
    unfold T
    rw [mem_neighborsFor]
    constructor
    · rintro ⟨hc,h⟩
      exact ⟨hc,fun ha ↦ h.2 (.inr (lt_of_le_of_ne ha h.1.symm)),
        fun ha ↦ h.2 (.inl (lt_of_le_of_ne ha h.1))⟩
    · rintro ⟨hc,h₁,h₂⟩
      exact ⟨hc,fun e ↦ h₂ e.le,fun h ↦ h.elim (fun h ↦ h₂ h.le) (fun h ↦ h₁ h.le)⟩
  have hn : z ∉ T := fun h ↦ ((hm _).mp h).2.1 le_rfl
  refine ⟨c,z,T,r,hs,?_,hz,hr,?_,ht,hm,?_,he,hx⟩
  · intro a b hab
    by_contra hne
    exact ((missing_zero _ _).mp hd a b hne).2 (.inl hab)
  · have hh : insert z T ⊆ colorPart c (c z) := by
      intro a ha
      simp only [colorPart,mem_filter,mem_univ,true_and]
      rcases mem_insert.mp ha with rfl|ha
      · rfl
      · exact ((hm _).mp ha).1
    have hl := card_le_card hh
    rwa [card_insert_of_notMem hn,ht] at hl
  · intro a ha hne hnot
    have hc : a ≤ z ∨ z ≤ a := by
      by_contra! hh
      exact hnot ((hm _).mpr ⟨ha,hh⟩)
    have hc' (b) (hb : b ∈ T) : a ≤ b ∨ b ≤ a :=
      hz a b (ha.trans ((hm _).mp hb).1.symm) hne (fun he ↦ hn (he ▸ hb))
    rcases hc with h₁|h₂
    · refine .inl ⟨lt_of_le_of_ne h₁ hne,fun b hb ↦ ?_⟩
      exact lt_of_le_not_ge ((hc' b hb).resolve_right (fun h ↦
        ((hm _).mp hb).2.1 (h.trans h₁))) (fun h ↦ ((hm _).mp hb).2.1 (h.trans h₁))
    · refine .inr ⟨lt_of_le_of_ne h₂ hne.symm,fun b hb ↦ ?_⟩
      exact lt_of_le_not_ge ((hc' b hb).resolve_left (fun h ↦
        ((hm _).mp hb).2.2 (h₂.trans h))) (fun h ↦ ((hm _).mp hb).2.2 (h₂.trans h))

#print axioms ChainParts.pivot_count
#print axioms ParallelRecipe.pivot_block
end
end KiwiLean.P6b.Exact

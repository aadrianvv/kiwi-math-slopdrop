import KiwiLean.R552.Survivors

/-!
# Each surviving switch witnesses a low-vacancy imbalance

In one of the two relevant blocks, one side acquires a free vertex
while the other side is unchanged. The witness can be taken from
either end of the switch.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High

variable {q d : ℕ} {a b : Vert q d} {M : State (Vert q d)}
    {G : SimpleGraph (Vert q d)} [DecidableRel G.Adj]
    {B : Finset (Vert q d)} {K : ℕ} {p : Vert q d × Vert q d}

def countSide (c : Colour q) (M : State (Vert q d)) := (part d c ∩ free M).card

def Skew (K : ℕ) (M : State (Vert q d)) : Prop :=
  ∃ c : Colour q, countSide c M ≤ K+2 ∧ countSide (bar c) M ≤ K+2 ∧
    countSide c M ≠ countSide (bar c) M

instance (K : ℕ) (M : State (Vert q d)) : Decidable (Skew K M) :=
  Classical.propDecidable _

def skewTest (K : ℕ) (M : State (Vert q d)) : ℝ := if Skew K M then 1 else 0

lemma skew_nonneg (K : ℕ) (M : State (Vert q d)) : 0 ≤ skewTest K M := by
  unfold skewTest
  split <;> norm_num

omit [DecidableRel G.Adj] in
lemma CanLink.selected_cost (_h : CanLink G M a b) :
    selectedCount G (link M a b) ≤ selectedCount G M + 1 := by
  have he : selected G (link M a b) ⊆ insert s(a,b) (selected G M) := by
    intro w hw
    obtain ⟨hw,hh⟩ := mem_inter.mp hw
    rcases mem_insert.mp hh with h' | h'
    · exact mem_insert.mpr (Or.inl h')
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hw,mem_of_mem_erase (mem_of_mem_erase h')⟩)
  unfold selectedCount
  exact_mod_cast (card_le_card he).trans (card_insert_le _ _)

omit [DecidableRel G.Adj] in
lemma skew_after (hM : IsMatching G M) (h : CanLink G M a b)
    (hne : side (mate M a) ≠ bar (side (mate M b)))
    (hk : vacancyCount (component (mate M a)) M ≤ K) (hn : ¬ Skew K M) :
    Skew K (link M a b) := by
  let c := side (mate M a)
  let N := link M a b
  have cap (J : State (Vert q d)) (hJ : vacancyCount (component (mate M a)) J ≤ (K:ℝ)+2) :
      countSide c J ≤ K+2 ∧ countSide (bar c) J ≤ K+2 := by
    rw [vacancy_eq_card] at hJ
    have hu : (component (mate M a) ∩ free J).card ≤ K+2 := by exact_mod_cast hJ
    exact ⟨(card_le_card (inter_subset_inter_right subset_union_left)).trans hu,
      (card_le_card (inter_subset_inter_right subset_union_right)).trans hu⟩
  obtain ⟨hu,hv⟩ := cap M (by linarith)
  have he : countSide c M = countSide (bar c) M :=
    Classical.byContradiction fun hh => hn ⟨c,hu,hv,hh⟩
  have h₁ : countSide c M < countSide c N := by
    have ha : mate M a ∉ part d c ∩ free M := fun hh => mate_not_free h.2.1 (mem_inter.mp hh).2
    have hi : insert (mate M a) (part d c ∩ free M) ⊆ part d c ∩ free N := by
      rw [show N = link M a b by rfl,h.free_after hM]
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨mem_part.mpr rfl,mem_insert_self _ _⟩
      obtain ⟨hu',hv'⟩ := mem_inter.mp hz
      exact mem_inter.mpr ⟨hu',mem_insert_of_mem (mem_insert_of_mem hv')⟩
    have hh := card_le_card hi
    rw [card_insert_of_notMem ha] at hh
    exact hh
  have h₂ : countSide (bar c) N = countSide (bar c) M := by
    have ha : side (mate M a) ≠ bar c := (bar_ne c).symm
    have hb : side (mate M b) ≠ bar c := fun he' => hne (by rw [he',bar_bar])
    unfold countSide N
    rw [h.free_after hM]
    congr 1
    ext z
    simp only [mem_inter,mem_insert,mem_part]
    grind
  obtain ⟨hc,hd⟩ := cap N ((h.vacancy_bound hM _).trans (by linarith))
  exact ⟨c,hc,hd,by rw [h₂,← he]; exact h₁.ne'⟩

theorem survivor_skew (hM : IsMatching G M) (hp : p ∈ survivors G B K M)
    (hn : ¬ Skew K M) : Skew K (link M p.1 p.2) := by
  obtain ⟨h,hne,_⟩ := survivor_link hM hp
  exact skew_after hM h hne (survivor_end hM hp).2.2.2.2 hn

#print axioms survivor_skew
end KiwiLean.R552.High

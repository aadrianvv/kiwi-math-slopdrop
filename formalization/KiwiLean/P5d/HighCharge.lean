import KiwiLean.P5d.HighRuns

/-! A charged run carries a 1/(r+1) fraction of the witnesses, and all
r separating jumps are outside its increment support. -/
namespace KiwiLean.P5d.High
open Finset
noncomputable section

variable {L d M A : ℕ} {s : Finset ℕ}

theorem split_heads (L : ℕ) (hs : s.Nonempty) :
    ∃ g : Finset Span, Jumps L s g ∧ g.card+1 = (heads L s).card ∧
      ∀ p ∈ g, p.2 ∈ heads L s ∧ ∀ i ∈ s, i < p.2 → i ≤ p.1 := by
  let T := (heads L s).erase (s.min' hs)
  let f (i : ℕ) : Span := (before s i,i)
  have he (i : ℕ) (hi : i ∈ T) := (mem_erase.mp hi).2
  have hh (i : ℕ) (hi : i ∈ T) : s.min' hs < i :=
    lt_of_le_of_ne (s.min'_le i (head_iff.mp (he i hi)).1) (mem_erase.mp hi).1.symm
  have hp (i : ℕ) (hi : i ∈ T) := before_spec (s.min'_mem hs) (hh i hi)
  have hc : (T.image f).card = T.card := card_image_of_injOn
    (fun _ _ _ _ h ↦ congrArg Prod.snd h)
  refine ⟨T.image f,?_,by rw [hc]; exact card_erase_add_one (first_head L hs),?_⟩
  · constructor
    · intro p h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact ⟨(hp i hi).1,(head_iff.mp (he i hi)).1⟩
    · intro p h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (head_iff.mp (he i hi)).2 _ (hp i hi).1 (hp i hi).2.1
    · intro p h q hq hne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
      rcases lt_trichotomy i j with hij|rfl|hji
      · exact Or.inl ((hp j hj).2.2 i (head_iff.mp (he i hi)).1 hij)
      · exact (hne rfl).elim
      · exact Or.inr ((hp i hi).2.2 j (head_iff.mp (he j hj)).1 hji)
  · intro p h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨he i hi,(hp i hi).2.2⟩

theorem heavy_fiber {t : Finset ℕ} (ht : t.Nonempty) (f : ℕ → ℕ)
    (hf : ∀ i ∈ s, f i ∈ t) :
    ∃ i ∈ t, s.card ≤ t.card * (s.filter (fun j ↦ f j = i)).card := by
  let F (i : ℕ) := (s.filter (fun j ↦ f j = i)).card
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup t ht F
  refine ⟨i,hi,?_⟩
  have hh : (∑ j ∈ t, F j) = s.card := by
    unfold F
    rw [sum_card_fiberwise_eq_card_filter s t f,filter_true_of_mem hf]
  have hb (j : ℕ) (hj : j ∈ t) : F j ≤ F i := (Finset.le_sup (f := F) hj).trans_eq he
  have hu := sum_le_sum hb
  rw [hh,sum_const,smul_eq_mul] at hu
  exact hu

theorem charge (hs : s.Nonempty) (hA : d*(2*L+1) ≤ A)
    (hn : ∀ g, Jumps L (parents M s) g → g.card < d) :
    ∃ (g : Finset Span) (u v : ℕ) (t : Finset ℕ),
      Jumps L (parents M s) g ∧ u ∈ parents M s ∧ v ∈ parents M s ∧
      u ≤ v ∧ v < u+A ∧ (∀ p ∈ g, p.2 ≤ u ∨ v ≤ p.1) ∧ t ⊆ s ∧
      (∀ j ∈ t, u ≤ j/M ∧ j/M ≤ v) ∧ s.card ≤ (g.card+1)*t.card := by
  let S := parents M s
  have hS : S.Nonempty := hs.image (fun i ↦ i/M)
  obtain ⟨g,hg,hc,hp⟩ := split_heads L hS
  have hq (j : ℕ) (hj : j ∈ s) : j/M ∈ S := mem_parents.mpr ⟨j,hj,rfl⟩
  let f (j : ℕ) := origin L S (j/M)
  have hh (j : ℕ) (hj : j ∈ s) := origin_spec L (hq j hj)
  obtain ⟨u,hu,hw⟩ := heavy_fiber (s := s) (t := heads L S) ⟨_,first_head L hS⟩ f
    (fun j hj ↦ (hh j hj).1)
  let t := s.filter (fun j ↦ f j = u)
  have ht : t.Nonempty := by
    by_contra he
    have hz : t.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
    change s.card ≤ (heads L S).card * t.card at hw
    rw [hz,mul_zero] at hw
    exact (card_pos.mpr hs).not_ge hw
  have ho (j : ℕ) (hj : j ∈ t) : origin L S (j/M) = u := (mem_filter.mp hj).2
  obtain ⟨i,hi,hv⟩ := Finset.exists_mem_eq_sup t ht (fun j ↦ j/M)
  have ht' : t ⊆ s := filter_subset _ _
  have hx : u ∈ S := (head_iff.mp hu).1
  have hy : i/M ∈ S := hq i (ht' hi)
  have hxy : u ≤ i/M := (ho i hi).symm.trans_le (hh i (ht' hi)).2.1
  have hright : ∀ a ∈ heads L S, a ≤ i/M → a ≤ u :=
    fun a ha ha' ↦ ((hh i (ht' hi)).2.2 a ha ha').trans_eq (ho i hi)
  have hsmall : i/M < u+A := by
    by_contra! he
    obtain ⟨g',hg',hc',_⟩ := linked hx hy ((Nat.add_le_add_left hA u).trans he) hright
    exact (hn g' hg').ne hc'
  refine ⟨g,u,i/M,t,hg,hx,hy,hxy,hsmall,?_,ht',?_,?_⟩
  · intro p h
    by_cases h' : p.2 ≤ i/M
    · exact Or.inl (hright _ (hp p h).1 h')
    exact Or.inr ((hp p h).2 _ hy (lt_of_not_ge h'))
  · intro j hj
    exact ⟨(ho j hj).symm.trans_le (hh j (ht' hj)).2.1,
      (Finset.le_sup (f := fun j ↦ j/M) hj).trans_eq hv⟩
  · rw [hc]
    exact hw

#print axioms charge
end
end KiwiLean.P5d.High

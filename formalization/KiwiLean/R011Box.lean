import KiwiLean.R011Forms
import KiwiLean.R011Pivots

namespace KiwiLean.R011
open Finset
variable {α : Type} [DecidableEq α] {s I : Finset α} {A B : Finset (Finset α)}
    {w : α → α → ℝ} {b : α → ℝ} {t : ℕ}

/-- The intersection with the pivot set gives a bijection onto all patterns. -/
private theorem realize_pattern (ch : Chart s A I w b) (ha : OnGround s A)
    (full : A.card = 2^I.card) : ∀ U ⊆ I, ∃ a ∈ A, a ∩ I = U := by
  have inj : Set.InjOn (fun a => a ∩ I) (↑A : Set (Finset α)) := by
    intro a ha' d hd eq
    change a ∩ I = d ∩ I at eq
    ext x
    by_cases hx : x ∈ s
    · have h : bit a x = bit d x := by rw [ch.repr a ha' x hx, ch.repr d hd x hx, eq]
      by_cases hxa : x ∈ a <;> simpa [bit, hxa] using h
    · simp [show x ∉ a from fun h => hx (ha a ha' h), show x ∉ d from fun h => hx (ha d hd h)]
  have he : A.image (fun a => a ∩ I) = I.powerset := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun _ _ =>
      mem_powerset.mpr inter_subset_right)
    rw [card_image_of_injOn inj, full, card_powerset]
  intro U hu
  exact mem_image.mp (he.symm ▸ mem_powerset.mpr hu : U ∈ A.image (fun a => a ∩ I))

/-- Testing the empty set, singletons and pairs rules out any row with
two nonzero coefficients. -/
private theorem signed_rows (ch : Chart s A I w b)
    (realize : ∀ U ⊆ I, ∃ a ∈ A, a ∩ I = U) {x : α} (hx : x ∈ s) :
    ∀ i ∈ I, w x i ≠ 0 →
      ((w x i = 1 ∧ b x = 0) ∨ (w x i = -1 ∧ b x = 1)) ∧
      (∀ j ∈ I, j ≠ i → w x j = 0) := by
  have binary (U : Finset α) (hu : U ⊆ I) :
      b x + (∑ i ∈ U, w x i) = 0 ∨ b x + (∑ i ∈ U, w x i) = 1 := by
    obtain ⟨a, ha, rfl⟩ := realize U hu
    rw [← ch.repr a ha x hx]
    by_cases h : x ∈ a <;> simp [bit, h]
  have z : b x = 0 ∨ b x = 1 := by simpa using binary ∅ (empty_subset _)
  have sign (i : α) (hi : i ∈ I) (nz : w x i ≠ 0) :
      (w x i = 1 ∧ b x = 0) ∨ (w x i = -1 ∧ b x = 1) := by
    have e := binary {i} (singleton_subset_iff.mpr hi)
    rw [sum_singleton] at e
    rcases z with h | h <;> rcases e with e | e
    · exact (nz (by linarith)).elim
    · exact Or.inl ⟨by linarith, h⟩
    · exact Or.inr ⟨by linarith, h⟩
    · exact (nz (by linarith)).elim
  intro i hi ni
  refine ⟨sign i hi ni, ?_⟩
  intro j hj ne
  by_contra nj
  have e := binary {j,i} (insert_subset hj (singleton_subset_iff.mpr hi))
  simp only [sum_insert (show j ∉ ({i} : Finset α) by simp [ne]), sum_singleton] at e
  rcases sign i hi ni with ⟨ui,vi⟩ | ⟨ui,vi⟩ <;>
    rcases sign j hj nj with ⟨uj,vj⟩ | ⟨uj,vj⟩ <;> rcases e with e | e <;> linarith

theorem box_of_chart (ch : Chart s A I w b) (ha : OnGround s A) (hb : OnGround s B)
    (h : Cross A B t) (aa : Active s A) (ab : Active s B)
    (full : A.card = 2^I.card) : ∃ K P N, Box s A I K P N := by
  classical
  have realize := realize_pattern ch ha full
  let K := s.filter (fun x => ∀ i ∈ I, w x i = 0)
  let P (i : α) := s.filter (fun x => w x i = 1)
  let N (i : α) := s.filter (fun x => w x i = -1)
  have side {i x : α} (hi : i ∈ I) :
      x ∈ P i ∪ N i ↔ x ∈ s ∧ w x i ≠ 0 := by
    simp only [P, N, mem_union, mem_filter]
    constructor
    · rintro (⟨hx, e⟩ | ⟨hx, e⟩) <;> exact ⟨hx, by rw [e]; norm_num⟩
    · rintro ⟨hx, nz⟩
      rcases (signed_rows ch realize hx i hi nz).1 with e | e
      · exact Or.inl ⟨hx, e.1⟩
      · exact Or.inr ⟨hx, e.1⟩
  have cover : K ∪ I.biUnion (fun i => P i ∪ N i) = s := by
    ext x
    rw [mem_union, mem_biUnion]
    constructor
    · rintro (hx | ⟨i, hi, hx⟩)
      · exact (mem_filter.mp hx).1
      · exact ((side hi).mp hx).1
    · intro hx
      by_cases hz : ∀ i ∈ I, w x i = 0
      · exact Or.inl (mem_filter.mpr ⟨hx, hz⟩)
      push Not at hz
      obtain ⟨i, hi, nz⟩ := hz
      exact Or.inr ⟨i, hi, (side hi).mpr ⟨hx, nz⟩⟩
  refine ⟨K, P, N, cover, ?_, ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro x hk hu
    obtain ⟨i, hi, hs⟩ := mem_biUnion.mp hu
    exact ((side hi).mp hs).2 ((mem_filter.mp hk).2 i hi)
  · intro i hi j hj ne
    apply disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨hx, nz⟩ := (side hi).mp hxi
    exact ((side hj).mp hxj).2 ((signed_rows ch realize hx i hi nz).2 j hj ne.symm)
  · intro i hi
    have self : w i i = 1 := by simp [ch.pivot i hi i hi]
    refine ⟨⟨i, mem_filter.mpr ⟨ch.sub hi, self⟩⟩, ?_, ?_⟩
    · obtain ⟨d, hd, hid⟩ := ab i (ch.sub hi)
      by_contra hn
      have pos : 0 < ∑ x ∈ d, w x i := by
        refine sum_pos' ?_ ⟨i, hid, by rw [self]; norm_num⟩
        intro x hxd
        have hx := hb d hd hxd
        by_cases nz : w x i = 0
        · exact nz.ge
        rcases (signed_rows ch realize hx i hi nz).1 with e | e
        · rw [e.1]; norm_num
        · exact (hn ⟨x, mem_filter.mpr ⟨hx, e.1⟩⟩).elim
      exact pos.ne' (ch.orthogonal hb h i hi d hd)
    · apply disjoint_left.mpr
      intro x hp hn
      have h₁ : w x i = 1 := (mem_filter.mp hp).2
      have h₂ : w x i = -1 := (mem_filter.mp hn).2
      linarith only [h₁, h₂]
  · have describe (a : Finset α) (ha' : a ∈ A) :
        a = K ∪ (a ∩ I).biUnion P ∪ (I \ (a ∩ I)).biUnion N := by
      have fixed (x : α) (hk : x ∈ K) : x ∈ a := by
        obtain ⟨hx, hz⟩ := mem_filter.mp hk
        obtain ⟨d, hd, hxd⟩ := aa x hx
        have val (u : Finset α) (hu : u ∈ A) : bit u x = b x := by
          rw [ch.repr u hu x hx, sum_eq_zero (fun i hi => hz i (mem_inter.mp hi).2), add_zero]
        have eq := (val a ha').trans (val d hd).symm
        simpa [bit, hxd] using eq
      have rule (i : α) (hi : i ∈ I) (x : α) (hxi : x ∈ P i ∪ N i) :
          x ∈ a ↔ (x ∈ P i ∧ i ∈ a) ∨ (x ∈ N i ∧ i ∉ a) := by
        obtain ⟨hx, nz⟩ := (side hi).mp hxi
        obtain ⟨sg, other⟩ := signed_rows ch realize hx i hi nz
        have eq := ch.repr a ha' x hx
        have e : (∑ j ∈ a ∩ I, w x j) = if i ∈ a then w x i else 0 := by
          split
          · next hia =>
              exact sum_eq_single_of_mem i (mem_inter.mpr ⟨hia, hi⟩)
                (fun j hj => other j (mem_inter.mp hj).2)
          · next hia =>
              exact sum_eq_zero fun j hj =>
                other j (mem_inter.mp hj).2 (fun he => hia (he ▸ (mem_inter.mp hj).1))
        rw [e] at eq
        rcases sg with ⟨u,v⟩ | ⟨u,v⟩ <;> by_cases hia : i ∈ a <;>
          by_cases hxa : x ∈ a <;> simp [P, N, bit, hxa, hia, hx, u, v] at eq ⊢ <;> norm_num
      ext x
      simp only [mem_union, mem_biUnion, mem_inter, mem_sdiff]
      constructor
      · intro hxa
        have hs := ha a ha' hxa
        rw [← cover] at hs
        rcases mem_union.mp hs with hk | hs
        · exact Or.inl (Or.inl hk)
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hs
        rcases (rule i hi x hxi).mp hxa with ⟨hp, hia⟩ | ⟨hn, hia⟩
        · exact Or.inl (Or.inr ⟨i, ⟨hia, hi⟩, hp⟩)
        · exact Or.inr ⟨i, ⟨hi, fun h => hia h.1⟩, hn⟩
      · rintro ((hk | ⟨i, ⟨hia, hi⟩, hp⟩) | ⟨i, ⟨hi, hia⟩, hn⟩)
        · exact fixed x hk
        · exact (rule i hi x (mem_union_left _ hp)).mpr (Or.inl ⟨hp, hia⟩)
        · exact (rule i hi x (mem_union_right _ hn)).mpr
            (Or.inr ⟨hn, fun h => hia ⟨h, hi⟩⟩)
    intro a
    constructor
    · exact fun ha' => ⟨a ∩ I, inter_subset_right, describe a ha'⟩
    · rintro ⟨U, hu, rfl⟩
      obtain ⟨d, hd, rfl⟩ := realize U hu
      rw [← describe d hd]
      exact hd

end KiwiLean.R011

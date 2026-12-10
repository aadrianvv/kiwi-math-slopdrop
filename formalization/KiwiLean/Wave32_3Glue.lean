module

public import KiwiLean.Wave32_3Blocks
public import Mathlib.Data.Finset.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-! Robust resolving blocks can be joined on disjoint ground sets. -/
public section

namespace KiwiLean.Wave32_3
open Finset

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem card_inter_map_inl (A : Finset (α ⊕ β)) (l : Finset α) :
    (A ∩ l.map Function.Embedding.inl).card = (A.toLeft ∩ l).card := by
  have he : A ∩ l.map Function.Embedding.inl = (A.toLeft ∩ l).map Function.Embedding.inl := by
    ext x; cases x <;> simp
  rw [he,card_map]

theorem card_inter_map_inr (A : Finset (α ⊕ β)) (l : Finset β) :
    (A ∩ l.map Function.Embedding.inr).card = (A.toRight ∩ l).card := by
  have he : A ∩ l.map Function.Embedding.inr = (A.toRight ∩ l).map Function.Embedding.inr := by
    ext x; cases x <;> simp
  rw [he,card_map]

private theorem robust_zero_profile {L : Finset (Finset α)} (hL : Robust L)
    {A : Finset α} (h : ∀ l ∈ L, (A ∩ l).card = 0) : A = ∅ := by
  by_contra hn
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  have hsingle : ({a} : Finset α) = ∅ := by
    apply hL.2 _ _ (by simp) (by simp)
    intro l hl
    have hs : ({a} : Finset α) ∩ l ⊆ A ∩ l := by
      intro x hx
      obtain ⟨he,hx⟩ := mem_inter.mp hx
      rw [mem_singleton.mp he] at hx ⊢
      exact mem_inter.mpr ⟨ha,hx⟩
    have hc := card_le_card hs
    simpa [h l hl] using hc
  exact (by simp : ({a} : Finset α) ≠ ∅) hsingle

private def glueRows (L : Finset (Finset α)) (R : Finset (Finset β)) :
    Finset (Finset (α ⊕ β)) :=
  (L.image (Finset.map Function.Embedding.inl)) ∪ (R.image (Finset.map Function.Embedding.inr))

private theorem glue_triple {L : Finset (Finset α)} {R : Finset (Finset β)}
    (hL : TripleFamily L) (hR : TripleFamily R) : TripleFamily (glueRows L R) := by
  intro l hl
  rcases mem_union.mp hl with hl | hr
  · obtain ⟨l,hl',rfl⟩ := mem_image.mp hl
    rw [card_map,hL l hl']
  · obtain ⟨r,hr',rfl⟩ := mem_image.mp hr
    rw [card_map,hR r hr']

private theorem glue_card (L : Finset (Finset α)) (R : Finset (Finset β)) :
    (glueRows L R).card ≤ L.card + R.card :=
  (card_union_le _ _).trans (Nat.add_le_add (card_image_le) (card_image_le))

private theorem glue_profile_left (L : Finset (Finset α)) (R : Finset (Finset β))
    {A B : Finset (α ⊕ β)}
    (h : ∀ l ∈ glueRows L R, (A ∩ l).card = (B ∩ l).card) :
    ∀ l ∈ L, (A.toLeft ∩ l).card = (B.toLeft ∩ l).card := by
  intro l hl
  simpa only [card_inter_map_inl] using
    h (l.map Function.Embedding.inl) (mem_union_left _ (mem_image_of_mem _ hl))

private theorem glue_profile_right (L : Finset (Finset α)) (R : Finset (Finset β))
    {A B : Finset (α ⊕ β)}
    (h : ∀ l ∈ glueRows L R, (A ∩ l).card = (B ∩ l).card) :
    ∀ r ∈ R, (A.toRight ∩ r).card = (B.toRight ∩ r).card := by
  intro r hr
  simpa only [card_inter_map_inr] using
    h (r.map Function.Embedding.inr) (mem_union_right _ (mem_image_of_mem _ hr))

omit [DecidableEq α] [DecidableEq β] in
private theorem glue_eq_of_halves {A B : Finset (α ⊕ β)} (hL : A.toLeft = B.toLeft)
    (hR : A.toRight = B.toRight) : A = B := by
  rw [← toLeft_disjSum_toRight (u := A),← toLeft_disjSum_toRight (u := B),hL,hR]

private theorem glue_robust {L : Finset (Finset α)} {R : Finset (Finset β)}
    (hL : Robust L) (hR : Robust R) : Robust (glueRows L R) := by
  refine ⟨?_,?_⟩
  · intro A B ha hb he
    have upA := card_toLeft_add_card_toRight (u := A)
    have upB := card_toLeft_add_card_toRight (u := B)
    have hleft := glue_profile_left L R he
    have hright := glue_profile_right L R he
    have hLe : A.toLeft = ∅ ↔ B.toLeft = ∅ := by
      exact ⟨fun hh => robust_zero_profile hL (fun l hl => by
        simpa [hh] using (hleft l hl).symm),fun hh => robust_zero_profile hL (fun l hl => by
        simpa [hh] using hleft l hl)⟩
    have hRe : A.toRight = ∅ ↔ B.toRight = ∅ := by
      exact ⟨fun hh => robust_zero_profile hR (fun l hl => by
        simpa [hh] using (hright l hl).symm),fun hh => robust_zero_profile hR (fun l hl => by
        simpa [hh] using hright l hl)⟩
    rw [← card_eq_zero,← card_eq_zero] at hLe hRe
    have caseL : A.toLeft.card = 3 ↔ B.toLeft.card = 3 := by omega
    have caseR : A.toRight.card = 3 ↔ B.toRight.card = 3 := by omega
    apply glue_eq_of_halves
    · by_cases h : A.toLeft.card = 3
      · exact hL.1 _ _ h (caseL.mp h) hleft
      · have hb' := fun hh => h (caseL.mpr hh)
        exact hL.2 _ _ (by omega) (by omega) hleft
    · by_cases h : A.toRight.card = 3
      · exact hR.1 _ _ h (caseR.mp h) hright
      · have hb' := fun hh => h (caseR.mpr hh)
        exact hR.2 _ _ (by omega) (by omega) hright
  · intro A B ha hb he
    apply glue_eq_of_halves
    · exact hL.2 _ _ (card_toLeft_le.trans ha) (card_toLeft_le.trans hb) (glue_profile_left L R he)
    · exact hR.2 _ _ (card_toRight_le.trans ha) (card_toRight_le.trans hb) (glue_profile_right L R he)

private def relabel (e : α ≃ β) (L : Finset (Finset α)) : Finset (Finset β) :=
  L.image (Finset.map e.toEmbedding)

omit [DecidableEq α] in
private theorem relabel_triple (e : α ≃ β) {L : Finset (Finset α)}
    (h : TripleFamily L) : TripleFamily (relabel e L) := by
  intro l hl
  obtain ⟨l,hl',rfl⟩ := mem_image.mp hl
  rw [card_map,h l hl']

omit [DecidableEq α] in
private theorem relabel_card (e : α ≃ β) (L : Finset (Finset α)) :
    (relabel e L).card = L.card := card_image_of_injective _ fun _ _ h => Finset.map_injective _ h

private theorem pull_profile (e : α ≃ β) {L : Finset (Finset α)} {A B : Finset β}
    (h : ∀ l ∈ relabel e L, (A ∩ l).card = (B ∩ l).card) :
    ∀ l ∈ L, (A.map e.symm.toEmbedding ∩ l).card = (B.map e.symm.toEmbedding ∩ l).card := by
  intro l hl
  have he := h (l.map e.toEmbedding) (mem_image_of_mem _ hl)
  have hc (X : Finset β) :
      (X.map e.symm.toEmbedding ∩ l).map e.toEmbedding = X ∩ l.map e.toEmbedding := by
    ext x
    simp
  rw [← hc A,← hc B,card_map,card_map] at he
  exact he

private theorem relabel_resolves (e : α ≃ β) {L : Finset (Finset α)}
    (h : Resolves L) : Resolves (relabel e L) := by
  intro A B hA hB he
  apply Finset.map_injective e.symm.toEmbedding
  apply h _ _ (by simpa using hA) (by simpa using hB)
  exact pull_profile e he

private theorem relabel_robust (e : α ≃ β) {L : Finset (Finset α)}
    (h : Robust L) : Robust (relabel e L) := by
  refine ⟨relabel_resolves e h.1,?_⟩
  intro A B hA hB he
  apply Finset.map_injective e.symm.toEmbedding
  apply h.2 _ _ (by simpa using hA) (by simpa using hB)
  exact pull_profile e he


end

theorem join_robust_blocks {n k m s : ℕ}
    (h₁ : ∃ L : Finset (Finset (Fin n)), TripleFamily L ∧ L.card ≤ m ∧ Robust L)
    (h₂ : ∃ L : Finset (Finset (Fin k)), TripleFamily L ∧ L.card ≤ s ∧ Robust L) :
    ∃ L : Finset (Finset (Fin (n+k))), TripleFamily L ∧ L.card ≤ m+s ∧ Robust L := by
  obtain ⟨L,hLt,hLc,hL⟩ := h₁
  obtain ⟨R,hRt,hRc,hR⟩ := h₂
  let e : Fin n ⊕ Fin k ≃ Fin (n+k) := finSumFinEquiv
  refine ⟨relabel e (glueRows L R),relabel_triple e (glue_triple hLt hRt),?_,
    relabel_robust e (glue_robust hL hR)⟩
  rw [relabel_card]
  exact (glue_card L R).trans (Nat.add_le_add hLc hRc)

/-- The blocks on 26 and 39 ground points yield robust families on
every multiple of thirteen from 26 on. -/
theorem robust_multiples (q : ℕ) (hq : 2 ≤ q) :
    ∃ L : Finset (Finset (Fin (13*q))), TripleFamily L ∧ L.card ≤ 8*q ∧ Robust L := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h2 : q=2
    · subst q
      obtain ⟨L,ht,hc,hr⟩ := block26
      exact ⟨L,ht,hc.le,hr⟩
    by_cases h3 : q=3
    · subst q
      obtain ⟨L,ht,hc,hr⟩ := block39
      exact ⟨L,ht,hc.le,hr⟩
    have hq' : 2 ≤ q-2 := by omega
    obtain ⟨L,hLt,hLc,hL⟩ := block26
    have h := join_robust_blocks (m := 16) ⟨L,hLt,hLc.le,hL⟩
      (ih (q-2) (by omega) hq')
    rwa [show 26+13*(q-2)=13*q by omega,show 16+8*(q-2)=8*q by omega] at h

theorem resolving_multiples (q : ℕ) (hq : 0 < q) :
    ∃ L : Finset (Finset (Fin (13*q))), TripleFamily L ∧ L.card ≤ 8*q ∧ Resolves L := by
  by_cases h : q=1
  · subst q
    obtain ⟨L,ht,hc,hr⟩ := block13
    exact ⟨L,ht,hc.le,hr⟩
  · obtain ⟨L,ht,hc,hr⟩ := robust_multiples q (by omega)
    exact ⟨L,ht,hc,hr.1⟩

#print axioms join_robust_blocks
#print axioms resolving_multiples
end KiwiLean.Wave32_3

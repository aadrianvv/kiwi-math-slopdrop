module

public import KiwiLean.P16a.TerminalPackLocal

/-! Suppression of a degree-two vertex. The surviving label represents
both original labels and can be a terminal even if neither of them was. -/
@[expose] public section
namespace KiwiLean.P16a.TerminalPack
open Finset

variable {E V : Type} [DecidableEq E] [DecidableEq V]
variable {A : Finset E} {p q : E → Finset V} {e f : E}

private def expand (e f : E) (B : Finset E) :=
  if f ∈ B then insert e B else B

private lemma recover {B : Finset E} (h : e ∉ B) : (expand e f B).erase e = B := by
  unfold expand
  split <;> simp [h]

private lemma lift_packing (he : e ∈ A)
    (ht : (A.erase e).card + (A.biUnion p).card ≥ A.card + ((A.erase e).biUnion q).card)
    (hg : ∀ B ⊆ A.erase e, Good q B → Good p (expand e f B))
    (h : Packed q (A.erase e)) : Packed p A := by
  obtain ⟨C,hc,hg',hn⟩ := h
  have he' (B) (hb : B ∈ C) : e ∉ B := fun h => notMem_erase _ _ ((hg' B hb).1 h)
  refine ⟨C.image (expand e f), ?_, ?_, ?_⟩
  · intro B hb₀ D hd₀ hne
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hb₀
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hd₀
    have hbd : Disjoint B D := hc hb hd (fun h => hne (congrArg _ h))
    change Disjoint (expand e f B) (expand e f D)
    unfold expand
    split_ifs with h₁ h₂
    · exact (disjoint_left.mp hbd h₁ h₂).elim
    · exact disjoint_insert_left.mpr ⟨he' D hd,hbd⟩
    · exact disjoint_insert_right.mpr ⟨he' B hb,hbd⟩
    · exact hbd
  · intro B hb₀
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hb₀
    obtain ⟨hb',hb''⟩ := hg' B hb
    refine ⟨?_, hg B hb' hb''⟩
    have hu := hb'.trans (erase_subset _ _)
    unfold expand
    split
    · exact insert_subset he hu
    · exact hu
  · have hi : Set.InjOn (expand e f) ↑C := by
      intro B hb D hd heq
      have hh := congrArg (fun X => X.erase e) heq
      simpa only [recover (he' B hb), recover (he' D hd)] using hh
    rw [card_image_iff.mpr hi]
    omega

/-- Eliminate a vertex incident to two labels, at least one of which
is ordinary. The new label joins the two remaining endpoints. -/
lemma contract {v : V} (hp : Valid p A) (ho : Sparse p A)
    (he : e ∈ A) (hf : f ∈ A) (hne : e ≠ f)
    (hve : v ∈ p e) (hvf : v ∈ p f) (he₂ : (p e).card = 2)
    (hv : ∀ i ∈ A, v ∈ p i → i = e ∨ i = f)
    (ih : ∀ q : E → Finset V, Valid q (A.erase e) → Sparse q (A.erase e) →
      Packed q (A.erase e)) : Packed p A := by
  let q (i : E) := if i = f then (p e).erase v ∪ (p f).erase v else p i
  have hqf : q f = (p e).erase v ∪ (p f).erase v := ite_eq_left rfl
  have he₁ : ((p e).erase v).card = 1 := by rw [card_erase_of_mem hve,he₂]
  have hcf : (q f).card ≤ 2 := by
    rw [hqf]
    refine (card_union_le _ _).trans ?_
    rw [he₁,card_erase_of_mem hvf]
    rcases hp f hf with h|h <;> omega
  have hcf' : 1 ≤ (q f).card := he₁ ▸
    card_le_card (show (p e).erase v ⊆ q f by rw [hqf]; exact subset_union_left)
  have hq : Valid q (A.erase e) := by
    intro i hi
    by_cases h : i = f
    · rw [h]; omega
    · simpa only [q, ite_eq_right h] using hp i (mem_erase.mp hi).2
  have ht : A.card + ((A.erase e).biUnion q).card ≤ (A.erase e).card + (A.biUnion p).card := by
    have hsub : (A.erase e).biUnion q ⊆ (A.biUnion p).erase v := by
      intro x hx₀
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx₀
      obtain ⟨hi',hi⟩ := mem_erase.mp hi
      by_cases h : i = f
      · rw [h,hqf] at hx
        rcases mem_union.mp hx with h|h
        · exact mem_erase.mpr ⟨(mem_erase.mp h).1,mem_biUnion.mpr ⟨e,he,(mem_erase.mp h).2⟩⟩
        · exact mem_erase.mpr ⟨(mem_erase.mp h).1,mem_biUnion.mpr ⟨f,hf,(mem_erase.mp h).2⟩⟩
      · rw [show q i = p i from ite_eq_right h] at hx
        exact mem_erase.mpr ⟨by rintro rfl; exact h ((hv i hi hx).resolve_left hi'),
          mem_biUnion.mpr ⟨i,hi,hx⟩⟩
    have hv' : v ∈ A.biUnion p := mem_biUnion.mpr ⟨e,he,hve⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hv'] at this
    rw [card_erase_of_mem he]
    have := card_pos.mpr (show (A.biUnion p).Nonempty from ⟨v,hv'⟩)
    omega
  have hvtx (B : Finset E) (hb : B ⊆ A.erase e) :
      ((expand e f B).biUnion p).card + B.card ≤
        (B.biUnion q).card + (expand e f B).card := by
    unfold expand
    by_cases h : f ∈ B
    · rw [ite_eq_left h,card_insert_of_notMem (show e ∉ B from fun h => notMem_erase _ _ (hb h))]
      have hs : (insert e B).biUnion p ⊆ insert v (B.biUnion q) := by
        intro x hx₀
        by_cases hxv : x = v
        · exact mem_insert.mpr (.inl hxv)
        obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx₀
        refine mem_insert.mpr (.inr (mem_biUnion.mpr ?_))
        rcases mem_insert.mp hi with rfl|hi
        · exact ⟨f,h,by rw [hqf]; exact mem_union_left _ (mem_erase.mpr ⟨hxv,hx⟩)⟩
        by_cases hif : i = f
        · subst i
          exact ⟨f,h,by rw [hqf]; exact mem_union_right _ (mem_erase.mpr ⟨hxv,hx⟩)⟩
        · exact ⟨i,hi,by simpa only [q, ite_eq_right hif] using hx⟩
      have := (card_le_card hs).trans (card_insert_le _ _)
      omega
    · rw [ite_eq_right h]
      have hsub : B.biUnion p ⊆ B.biUnion q := by
        intro x hx
        obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
        have hif : i ≠ f := by rintro rfl; exact h hi
        exact mem_biUnion.mpr ⟨i,hi,by simpa only [q, ite_eq_right hif] using hx⟩
      exact Nat.add_le_add_right (card_le_card hsub) _
  have hterm (B : Finset E) : (expand e f B).filter (fun i => (p i).card = 1) ⊆
      B.filter (fun i => (q i).card = 1) := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    have hie : i ≠ e := by rintro rfl; omega
    refine mem_filter.mpr ⟨?_, ?_⟩
    · unfold expand at hi
      split at hi
      · exact (mem_insert.mp hi).resolve_left hie
      · exact hi
    · by_cases h : i = f
      · subst i
        have h := card_union_le ((p e).erase v) ((p f).erase v)
        rw [← hqf, he₁,card_erase_of_mem hvf] at h
        omega
      · simpa only [q, ite_eq_right h] using hi'
  refine lift_packing (f := f) he ht ?_ (ih q hq ?_)
  · intro B hb h
    exact ⟨by have := hvtx B hb; have := h.1; omega, (card_le_card (hterm B)).trans h.2⟩
  · intro B hb h
    have hs : expand e f B ⊆ A := by
      have hu := hb.trans (erase_subset _ _)
      unfold expand
      split
      · exact insert_subset he hu
      · exact hu
    have h' := ho (expand e f B) hs (fun i hi hi' => by
      obtain ⟨hi,hi'⟩ := mem_filter.mp (hterm B (mem_filter.mpr ⟨hi,hi'⟩))
      exact h i hi hi')
    have := hvtx B hb
    omega

end KiwiLean.P16a.TerminalPack

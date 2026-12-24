import Mathlib

/-! If cross comparabilities are sparse and the isolate misses few core
vertices, it lies wholly below or wholly above its comparable core vertices. -/
namespace KiwiLean.P6b.TwoPart
open Finset
noncomputable section

variable {V : Type} [PartialOrder V] [DecidableEq V]

open Classical in
theorem isolate_orientation (A B : Finset V) (x : V)
    {D E : ℕ}
    (hA : 2*D+E < A.card) (hB : 2*D+E < B.card)
    (hAB : ∀ a ∈ A, (B.filter (fun b ↦ a < b)).card ≤ D)
    (hBA : ∀ b ∈ B, (A.filter (fun a ↦ b < a)).card ≤ D)
    (hAB' : ∀ a ∈ A, (B.filter (fun b ↦ b < a)).card ≤ D)
    (hBA' : ∀ b ∈ B, (A.filter (fun a ↦ a < b)).card ≤ D)
    (hIA : (A.filter (fun a ↦ ¬a<x ∧ ¬x<a)).card ≤ E)
    (hIB : (B.filter (fun b ↦ ¬b<x ∧ ¬x<b)).card ≤ E) :
    (∀ y ∈ A ∪ B, ¬ y < x) ∨ (∀ y ∈ A ∪ B, ¬ x < y) := by
  classical
  let P (C : Finset V) := C.filter (fun y ↦ y<x)
  let S (C : Finset V) := C.filter (fun y ↦ x<y)
  let I (C : Finset V) := C.filter (fun y ↦ ¬y<x ∧ ¬x<y)
  have hc (C : Finset V) : C.card ≤ (P C).card+(S C).card+(I C).card := by
    have H : C ⊆ P C ∪ S C ∪ I C := by
      intro y hy
      by_cases hp : y<x
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy,hp⟩))
      by_cases hs : x<y
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy,hs⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨hy,hp,hs⟩)
    exact (card_le_card H).trans ((card_union_le _ _).trans (add_le_add (card_union_le _ _) le_rfl))
  have no_cross_left : ∀ a ∈ A, ∀ b ∈ B, ¬ (a < x ∧ x < b) := by
    intro a ha b hb ⟨hax,hxb⟩
    have hp : (P A).card ≤ D := (card_le_card (fun y hy ↦
      mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.trans hxb⟩)).trans (hBA' b hb)
    have hs : (S B).card ≤ D := (card_le_card (fun y hy ↦
      mem_filter.mpr ⟨(mem_filter.mp hy).1,hax.trans (mem_filter.mp hy).2⟩)).trans (hAB a ha)
    have hpa : D < (S A).card := by
      have hh := hc A
      change (I A).card ≤ E at hIA
      omega
    have hsb : D < (P B).card := by
      have hh := hc B
      change (I B).card ≤ E at hIB
      omega
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.zero_lt_of_lt hsb)
    obtain ⟨hyB,hyx⟩ := mem_filter.mp hy
    have H : (S A).card ≤ D := (card_le_card (fun z hz ↦
      mem_filter.mpr ⟨(mem_filter.mp hz).1,hyx.trans (mem_filter.mp hz).2⟩)).trans (hBA y hyB)
    omega
  have no_cross_right : ∀ b ∈ B, ∀ a ∈ A, ¬ (b < x ∧ x < a) := by
    intro b hb a ha ⟨hbx,hxa⟩
    have hp : (P B).card ≤ D := (card_le_card (fun y hy ↦
      mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.trans hxa⟩)).trans (hAB' a ha)
    have hs : (S A).card ≤ D := (card_le_card (fun y hy ↦
      mem_filter.mpr ⟨(mem_filter.mp hy).1,hbx.trans (mem_filter.mp hy).2⟩)).trans (hBA b hb)
    have hpa : D < (S B).card := by
      have hh := hc B
      change (I B).card ≤ E at hIB
      omega
    have hsb : D < (P A).card := by
      have hh := hc A
      change (I A).card ≤ E at hIA
      omega
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.zero_lt_of_lt hsb)
    obtain ⟨hyA,hyx⟩ := mem_filter.mp hy
    have H : (S B).card ≤ D := (card_le_card (fun z hz ↦
      mem_filter.mpr ⟨(mem_filter.mp hz).1,hyx.trans (mem_filter.mp hz).2⟩)).trans (hAB y hyA)
    omega
  have some_comp (C : Finset V) (hI : (I C).card ≤ E) (hC : E < C.card) :
      ∃ y ∈ C, y<x ∨ x<y := by
    by_contra! h
    have hs : C ⊆ I C := fun y hy ↦ mem_filter.mpr ⟨hy,h y hy⟩
    exact (not_lt_of_ge ((card_le_card hs).trans hI)) hC
  by_contra! h
  obtain ⟨⟨a,ha,hax⟩,⟨b,hb,hxb⟩⟩ := h
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · obtain ⟨y,hy,hyx|hxy⟩ := some_comp B hIB (by omega)
    · exact no_cross_right y hy b hb ⟨hyx,hxb⟩
    · exact no_cross_left a ha y hy ⟨hax,hxy⟩
  · exact no_cross_left a ha b hb ⟨hax,hxb⟩
  · exact no_cross_right a ha b hb ⟨hax,hxb⟩
  · obtain ⟨y,hy,hyx|hxy⟩ := some_comp A hIA (by omega)
    · exact no_cross_left y hy b hb ⟨hyx,hxb⟩
    · exact no_cross_right a ha y hy ⟨hax,hxy⟩

#print axioms isolate_orientation
end
end KiwiLean.P6b.TwoPart

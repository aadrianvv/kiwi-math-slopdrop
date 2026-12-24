module

public import KiwiLean.SpeyerP2bcSupport.FiniteRankAxioms

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical
variable {E : Type*} [Finite E]

noncomputable def markedRank (r : Set E → ℤ) (C : Set E → Prop) (A : Set (Option E)) : ℤ :=
  r (Option.some ⁻¹' A) + if none ∈ A ∧ ¬C (Option.some ⁻¹' A) then 1 else 0

structure ModularCutAxioms (r : Set E → ℤ) (C : Set E → Prop) : Prop where
  up : ∀ {X Y}, X ⊆ Y → C X → C Y
  sameRank : ∀ {X Y}, X ⊆ Y → r X = r Y → C Y → C X
  inter : ∀ {X Y}, C X → C Y → r X+r Y=r (X∩Y)+r (X∪Y) → C (X∩Y)

namespace ModularCutAxioms
variable {r : Set E → ℤ} {C : Set E → Prop}

omit [Finite E] in
theorem markedRank_mono (h : FiniteRankAxioms r) (c : ModularCutAxioms r C) :
    Monotone (markedRank r C) := by
  intro A B hAB
  have hOld : Option.some ⁻¹' A ⊆ Option.some ⁻¹' B := preimage_mono hAB
  have hr := h.mono hOld
  unfold markedRank
  split_ifs with ha hb
  all_goals try omega
  have HC : C (Option.some ⁻¹' B) := by tauto
  have hd : r (Option.some ⁻¹' A) ≠ r (Option.some ⁻¹' B) :=
    fun e => ha.2 (c.sameRank hOld e HC)
  omega

omit [Finite E] in
set_option maxHeartbeats 600000 in
theorem markedRank_submod (h : FiniteRankAxioms r) (c : ModularCutAxioms r C) :
    Submodular (markedRank r C) := by
  intro A B
  set X := Option.some ⁻¹' A
  set Y := Option.some ⁻¹' B
  have H := h.submod X Y
  change r (X∩Y)+r (X∪Y) ≤ r X+r Y at H
  unfold markedRank
  rw [preimage_inter,preimage_union]
  have U₁ : ¬C (X∪Y) → ¬C X := mt (c.up subset_union_left)
  have U₂ : ¬C (X∪Y) → ¬C Y := mt (c.up subset_union_right)
  have Slack : C X → C Y → ¬C (X∩Y) → r (X∩Y)+r (X∪Y)+1 ≤ r X+r Y := by
    intro cx cy hI
    have ne : r X+r Y ≠ r (X∩Y)+r (X∪Y) := fun e => hI (c.inter cx cy e)
    omega
  simp only [mem_inter_iff,mem_union]
  change r (X∩Y) + (if (none∈A ∧ none∈B) ∧ ¬C (X∩Y) then 1 else 0) +
    (r (X∪Y) + (if (none∈A ∨ none∈B) ∧ ¬C (X∪Y) then 1 else 0)) ≤
      r X + (if none∈A ∧ ¬C X then 1 else 0) + (r Y + (if none∈B ∧ ¬C Y then 1 else 0))
  by_cases a : none∈A <;> by_cases b : none∈B <;> by_cases x : C X <;> by_cases y : C Y <;>
    by_cases u : C (X∪Y) <;> by_cases i : C (X∩Y) <;>
    simp [a,b,x,y,u,i] at U₁ U₂ Slack ⊢ <;> omega

theorem option_card_split (A : Set (Option E)) :
    zCard A = zCard (Option.some ⁻¹' A) + if none∈A then 1 else 0 := by
  let S := Option.some '' (Option.some ⁻¹' A)
  have E : zCard S = zCard (Option.some ⁻¹' A) := by
    unfold zCard S
    have he : Function.Injective (Option.some : E → Option E) := fun _ _ h => Option.some.inj h
    rw [he.encard_image]
  have h0 : none ∉ S := by rintro ⟨i,_,h⟩; cases h
  by_cases h : none∈A
  · have eq : A = insert none S := by
      ext i
      cases i with
      | none => simp [h]
      | some i => simp [S]
    rw [ite_eq_left h,←E,eq,zCard_insert h0]
  · have eq : A = S := by ext i; cases i <;> simp [h,S]
    rw [ite_eq_right h,←E,eq,add_zero]

theorem markedRank_axioms (h : FiniteRankAxioms r) (c : ModularCutAxioms r C) :
    FiniteRankAxioms (markedRank r C) :=
  ⟨by simp [markedRank,h.empty], c.markedRank_mono h,c.markedRank_submod h,
    fun A => by
      rw [option_card_split,markedRank]
      have K := h.card_le (Option.some ⁻¹' A)
      split_ifs <;> simp_all
      omega⟩

#print axioms markedRank_axioms
end ModularCutAxioms
end KiwiLean.Speyer.Structure.Penultimate

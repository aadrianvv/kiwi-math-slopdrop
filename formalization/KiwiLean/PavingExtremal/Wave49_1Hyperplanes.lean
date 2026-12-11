import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace KiwiLean.Wave49_1
open scoped BigOperators

variable {E : Type*} [DecidableEq E] [Fintype E]

structure Hyperplanes (E : Type*) [DecidableEq E] [Fintype E] (r : ℕ) where
  blocks : Finset (Finset E)
  size_low : ∀ F∈blocks,r-1≤F.card
  pair_inter : ∀ F∈blocks, ∀ G∈blocks, F≠G → (F∩G).card≤r-2
  cover_small : ∀ U : Finset E, U.card=r-1 → ∃ F∈blocks,U⊆F
  coloopless : ∀ F∈blocks,F.card≤Fintype.card E-2

variable {r : ℕ}

def bases (P : Hyperplanes E r) : Finset (Finset E) :=
  Finset.univ.powersetCard r \ (P.blocks.biUnion (fun H => H.powersetCard r))

theorem mem_bases (P : Hyperplanes E r) (S : Finset E) :
    S∈bases P ↔ S.card=r ∧ ∀ F∈P.blocks, ¬S⊆F := by
  constructor
  · intro h
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp h
    have H := (Finset.mem_powersetCard.mp hm).2
    exact ⟨H,fun F hF hSF => hn (Finset.mem_biUnion.mpr ⟨F,hF,Finset.mem_powersetCard.mpr ⟨hSF,H⟩⟩)⟩
  · rintro ⟨H,h⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,H⟩,?_⟩
    rintro hU
    obtain ⟨F,hF,hSF⟩ := Finset.mem_biUnion.mp hU
    exact h F hF (Finset.mem_powersetCard.mp hSF).1

theorem small_unique (P : Hyperplanes E r) (hr : 2≤r) (S : Finset E) (hS : r-1≤S.card)
    (F G : Finset E) (hF : F∈P.blocks) (hG : G∈P.blocks) (hf : S⊆F) (hg : S⊆G) :
    F=G := by
  by_contra h
  have H := P.pair_inter F hF G hG h
  have H' := Finset.card_le_card ((show S ⊆ F ∩ G from fun x hx => Finset.mem_inter.mpr ⟨hf hx,hg hx⟩))
  omega

theorem disjoint_power (P : Hyperplanes E r) (hr : 2≤r) (k : ℕ) (hk : r-1≤k) :
    ∀ F∈P.blocks, ∀ G∈P.blocks, F≠G → Disjoint (F.powersetCard k) (G.powersetCard k) := by
  intro F hF G hG hNe
  apply Finset.disjoint_left.mpr
  intro S hS hS'
  obtain ⟨hf,hk'⟩ := Finset.mem_powersetCard.mp hS
  have hg := (Finset.mem_powersetCard.mp hS').1
  apply hNe
  exact small_unique P hr S (hk' ▸ hk) F G hF hG hf hg

theorem small_total (P : Hyperplanes E r) (hr : 2≤r) :
    (∑ F∈P.blocks,F.card.choose (r-1))=(Fintype.card E).choose (r-1) := by
  have E : P.blocks.biUnion (fun F => F.powersetCard (r-1))=(Finset.univ : Finset E).powersetCard (r-1) := by
    ext S
    constructor
    · intro h
      obtain ⟨F,_,hF⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp hF).2⟩
    · intro h
      have hh := (Finset.mem_powersetCard.mp h).2
      obtain ⟨F,hF,hS⟩ := P.cover_small S hh
      exact Finset.mem_biUnion.mpr ⟨F,hF,Finset.mem_powersetCard.mpr ⟨hS,hh⟩⟩
  have H := congrArg Finset.card E
  rw [Finset.card_biUnion (disjoint_power P hr (r-1) le_rfl)] at H
  simpa only [Finset.card_powersetCard,Finset.card_univ] using H

theorem bases_card_plus_nonbases (P : Hyperplanes E r) (hr : 2≤r) :
    (bases P).card+(∑ F∈P.blocks,F.card.choose r)=(Fintype.card E).choose r := by
  let U := (Finset.univ : Finset E).powersetCard r
  let V := P.blocks.biUnion (fun F => F.powersetCard r)
  have hsub : V⊆U := by
    intro S h
    obtain ⟨F,_,H⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp H).2⟩
  have H : V.card=∑ F∈P.blocks,F.card.choose r := by
    simpa only [Finset.card_powersetCard] using
      Finset.card_biUnion (disjoint_power P hr r (Nat.sub_le ..))
  change (U \ V).card+_ = _
  rw [←H,Finset.card_sdiff_of_subset hsub,Nat.sub_add_cancel (Finset.card_le_card hsub)]
  simp [U]

#print axioms small_total
#print axioms bases_card_plus_nonbases
end KiwiLean.Wave49_1

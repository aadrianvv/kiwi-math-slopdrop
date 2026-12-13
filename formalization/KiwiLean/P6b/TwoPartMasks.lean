import KiwiLean.P6b.TwoPartWeave
import KiwiLean.P6b.ShuffleRealization

/-! Legal masks give core orders, and the order determines its mask. -/
namespace KiwiLean.P6b.TwoPart
open Finset
open scoped Classical
noncomputable section

abbrev Core (m j : ℕ) := Fin m ⊕ Fin j

variable {V : Type} {m j q K D : ℕ}

def owner : Core m j → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

def failures (n j K D : ℕ) := ((range n).powersetCard j).filter (fun S ↦
  ((range K) ∩ S).card ≤ D ∨ (S \ range K).card ≤ D ∨ (range K \ S).card ≤ D ∨
    (range n \ (range K ∪ S)).card ≤ D)

def ranks (m j : ℕ) (S : Finset ℕ) : Core m j → ℕ :=
  if h : S ∈ (range (m+j)).powersetCard j then
    Sum.elim ((range (m+j) \ S).orderEmbOfFin (show (range (m+j) \ S).card = m by
      rw [card_sdiff_of_subset (mem_powersetCard.mp h).1,card_range,(mem_powersetCard.mp h).2,
        Nat.add_sub_cancel])) (S.orderEmbOfFin (mem_powersetCard.mp h).2)
  else fun _ ↦ 0

theorem ranks_mem {S : Finset ℕ} (h : S ∈ (range (m+j)).powersetCard j) (x : Core m j) :
    ranks m j S x < m+j ∧ (ranks m j S x ∈ S ↔ owner x = true) := by
  rw [ranks,dite_eq_left h]
  rcases x with a|b
  · have ht : (range (m+j) \ S).card = m := by
      rw [card_sdiff_of_subset (mem_powersetCard.mp h).1,card_range,(mem_powersetCard.mp h).2,
        Nat.add_sub_cancel]
    obtain ⟨hl,hn⟩ := mem_sdiff.mp ((range (m+j) \ S).orderEmbOfFin_mem ht a)
    exact ⟨mem_range.mp hl,iff_of_false hn Bool.false_ne_true⟩
  · have hu := S.orderEmbOfFin_mem (mem_powersetCard.mp h).2 b
    exact ⟨mem_range.mp ((mem_powersetCard.mp h).1 hu),iff_of_true hu rfl⟩

theorem ranks_unique {S T : Finset ℕ} (h : S ∈ (range (m+j)).powersetCard j)
    (ht : T ∈ (range (m+j)).powersetCard j) (he : ranks m j S = ranks m j T) :
    S = T := by
  have H (U : Finset ℕ) (hu : U ∈ (range (m+j)).powersetCard j) :
      Set.range (fun b : Fin j ↦ ranks m j U (.inr b)) = (U : Set ℕ) := by
    rw [ranks,dite_eq_left hu]
    exact U.range_orderEmbOfFin (mem_powersetCard.mp hu).2
  apply coe_injective
  rw [← H S h,← H T ht,he]

variable [PartialOrder V]

structure SparseChains (e : Core m j ⊕ Fin q ≃ V) (D : ℕ) : Prop where
  left : StrictMono (fun a : Fin m ↦ baseMap e (.inl a))
  right : StrictMono (fun b : Fin j ↦ baseMap e (.inr b))
  lr₁ : ∀ b : Fin j, (univ.filter (fun a ↦ baseMap e (.inl a) < baseMap e (.inr b))).card ≤ D
  lr₂ : ∀ a : Fin m, (univ.filter (fun b ↦ baseMap e (.inl a) < baseMap e (.inr b))).card ≤ D
  rl₁ : ∀ a : Fin m, (univ.filter (fun b ↦ baseMap e (.inr b) < baseMap e (.inl a))).card ≤ D
  rl₂ : ∀ b : Fin j, (univ.filter (fun a ↦ baseMap e (.inr b) < baseMap e (.inl a))).card ≤ D

theorem ranks_order (e : Core m j ⊕ Fin q ≃ V) (hc : SparseChains e D)
    {S : Finset ℕ} (h : S ∈ (range (m+j)).powersetCard j)
    (hK : K ≤ m+j) (hg : S ∉ failures (m+j) j K D) :
    CoreOrder e (ranks m j S) := by
  let R := fun a b ↦ baseMap e (.inl a) < baseMap e (.inr b)
  let Q := fun b a ↦ baseMap e (.inr b) < baseMap e (.inl a)
  have hmid := ordered_mask_legal (D := D) h hK R Q
    (fun h₁ h₂ h₃ ↦ (hc.left.monotone h₁).trans_lt (h₃.trans_le (hc.right.monotone h₂)))
    (fun h₁ h₂ h₃ ↦ (hc.right.monotone h₁).trans_lt (h₃.trans_le (hc.left.monotone h₂)))
    hc.lr₁ hc.lr₂ hc.rl₁ hc.rl₂
  unfold failures at hg
  rw [mem_filter] at hg
  have H := not_and.mp hg h
  push Not at H
  obtain ⟨hT,hS,hr,hq⟩ := hmid H.1 H.2.1 H.2.2.1 H.2.2.2
  have hl : StrictMono (fun a : Fin m ↦ ranks m j S (.inl a)) := by
    rw [ranks,dite_eq_left h]
    exact ((range (m+j) \ S).orderEmbOfFin hT).strictMono
  have hu : StrictMono (fun b : Fin j ↦ ranks m j S (.inr b)) := by
    rw [ranks,dite_eq_left h]
    exact (S.orderEmbOfFin hS).strictMono
  have hne (a : Fin m) (b : Fin j) : ranks m j S (.inl a) ≠ ranks m j S (.inr b) := by
    intro he
    have H' := (ranks_mem h (.inr b)).2.mpr rfl
    rw [← he] at H'
    exact Bool.false_ne_true ((ranks_mem h (.inl a)).2.mp H')
  constructor
  · rintro (a|b) (c|d) he
    · exact congrArg Sum.inl (hl.injective he)
    · exact (hne _ _ he).elim
    · exact (hne _ _ he.symm).elim
    · exact congrArg Sum.inr (hu.injective he)
  · intro x
    simpa only [Core,Fintype.card_sum,Fintype.card_fin] using (ranks_mem h x).1
  · rintro (a|b) (c|d) he
    · exact hl (hc.left.lt_iff_lt.mp he)
    · rw [ranks,dite_eq_left h]
      exact hr _ _ he
    · rw [ranks,dite_eq_left h]
      exact hq _ _ he
    · exact hu (hc.right.lt_iff_lt.mp he)

#print axioms ranks_unique
#print axioms ranks_order
end
end KiwiLean.P6b.TwoPart

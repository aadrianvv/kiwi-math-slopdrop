import KiwiLean.R552.Discarded

/-!
# Comparing families after finitely many additions and deletions

No independence of bad events is required. We count the surviving
members of the original family by the first two inclusion–exclusion
terms, then split the perturbed family according to its exact new set.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Sparse

variable {ι α : Type*} [DecidableEq ι]

private lemma elementary (S : Finset ι) :
    (if S = ∅ then 1 else 0) + S.card ≤ 1 + S.card.choose 2 := by
  by_cases he : S = ∅
  · simp [he]
  rw [ite_eq_right he,zero_add]
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  cases S.card with
  | zero => omega
  | succ n =>
    rw [Nat.choose_succ_succ n 1,Nat.choose_one_right]
    omega

private lemma pairs (L S : Finset ι) :
    ((L.powersetCard 2).filter (fun F => F ⊆ S)).card = (L ∩ S).card.choose 2 := by
  rw [← card_powersetCard]
  congr 1
  ext F
  simp only [mem_filter,mem_powersetCard,subset_inter_iff]
  tauto

variable [Fintype α]

theorem survivors (L : Finset ι) (u : α → Finset ι) :
    Nat.card {a // L ∩ u a = ∅} + (∑ e ∈ L, Nat.card {a // e ∈ u a}) ≤
      Nat.card α + ∑ F ∈ L.powersetCard 2, Nat.card {a // F ⊆ u a} := by
  classical
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]
  rw [sum_comm (s := L),sum_comm (s := L.powersetCard 2)]
  have he : Fintype.card α = ∑ _ : α, (1 : ℕ) := by simp
  rw [he,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← card_filter,← card_filter,filter_mem_eq_inter,pairs]
  exact elementary (L ∩ u a)

private lemma split (L : Finset ι) (g : Finset ι → ℕ) :
    ∑ S ∈ L.powerset, g S = g ∅ + (∑ e ∈ L, g {e}) + omitted L 1 g := by
  let T := L.powerset.erase ∅
  have hh : T.filter (fun S => 1 < S.card) = L.powerset.filter (fun S => 1 < S.card) := by
    ext S
    simp only [T,mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨by intro e; simp [e] at h,h.1⟩,h.2⟩⟩
  have hl : T.filter (fun S => ¬1 < S.card) = L.powersetCard 1 := by
    ext S
    simp only [T,mem_filter,mem_erase,mem_powerset,mem_powersetCard]
    grind
  have h := sum_filter_add_sum_filter_not T (fun S => 1 < S.card) g
  rw [hh,hl,powersetCard_one,sum_map] at h
  rw [← add_sum_erase L.powerset g (by simp : (∅ : Finset ι) ∈ L.powerset),← h,omitted]
  simp only [Function.Embedding.coeFn_mk]
  omega

def fiber (L : Finset ι) (u : α → Finset ι) (F : Finset ι) : ℕ :=
  Nat.card {a // L ∩ u a = F}

theorem split_total (L : Finset ι) (u : α → Finset ι) :
    Nat.card α = fiber L u ∅ + (∑ e ∈ L, fiber L u {e}) + omitted L 1 (fiber L u) := by
  classical
  rw [← split]
  simp only [fiber,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [← card_univ]
  exact card_eq_sum_card_fiberwise (f := fun a => L ∩ u a)
    (fun _ _ => mem_powerset.mpr inter_subset_left)

#print axioms survivors
#print axioms split_total
end KiwiLean.R552.Sparse

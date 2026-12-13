module

public import KiwiLean.P16a.RandomCount
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype

/-! A uniformly random permutation sends a fixed subset to a uniform subset
of the same size. This gives the exact without-replacement probability. -/
@[expose] public section
namespace KiwiLean.P16a.Sharp
open Finset
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

def hit (D S : Finset α) := univ.filter (fun σ : Equiv.Perm α => D.image σ ⊆ S)

private def fiber (D U : Finset α) :=
  univ.filter (fun σ : Equiv.Perm α => D.image σ = U)

private lemma fiber_le (D : Finset α) {U V : Finset α} (h : U.card = V.card) :
    (fiber D U).card ≤ (fiber D V).card := by
  let e : ↥U ≃ ↥V := equivOfCardEq h
  let τ : Equiv.Perm α := Equiv.extendSubtype (p := (· ∈ U)) (q := (· ∈ V)) e
  have he (x : α) (hx : x ∈ U) : τ x ∈ V :=
    Equiv.extendSubtype_mem (p := (· ∈ U)) (q := (· ∈ V)) e x hx
  refine card_le_card_of_injOn (fun σ : Equiv.Perm α => σ.trans τ) ?_ ?_
  · intro σ hσ
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change D.image (τ ∘ σ) = V
    rw [← image_image, (mem_filter.mp hσ).2]
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact he y hy
    · rw [card_image_of_injective _ τ.injective, h]
  · intro σ _ σ' _ hσ
    exact Equiv.ext fun x => τ.injective (DFunLike.congr_fun hσ x)

private lemma hit_eq (D S : Finset α) :
    (hit D S).card = S.card.choose D.card * (fiber D D).card := by
  calc
    _ = ∑ U ∈ S.powersetCard D.card, (fiber D U).card := by
      unfold hit fiber
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun σ _ => ?_
      rw [sum_ite_eq]
      simp only [mem_powersetCard,card_image_of_injective _ σ.injective,and_true]
    _ = _ := by
      rw [← card_powersetCard, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun U hU => ?_
      have he := (mem_powersetCard.mp hU).2
      exact le_antisymm (fiber_le D he) (fiber_le D he.symm)

theorem hit_count (D S : Finset α) :
    ((hit D S).card : ℝ) = Fintype.card (Equiv.Perm α) *
      ((S.card.choose D.card : ℝ) / (Fintype.card α).choose D.card) := by
  have he := hit_eq D univ
  simp [hit] at he
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (Nat.choose_pos (card_le_univ D))
  rw [hit_eq, ← mul_div_assoc, eq_div_iff hp.ne']
  exact_mod_cast (show S.card.choose D.card * (fiber D D).card *
    (Fintype.card α).choose D.card = Fintype.card (Equiv.Perm α) * S.card.choose D.card by
      rw [he]; ring)

end
end KiwiLean.P16a.Sharp

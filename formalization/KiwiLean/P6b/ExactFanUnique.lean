import KiwiLean.P6b.ExactFanNormalization
import KiwiLean.P6b.ExactWordEndCounts

/-! Any nonempty fan fixes the interleaving solely from its ordered
colors and number of leaves. Repeated leaf identities are not needed. -/
namespace KiwiLean.P6b.Exact
open Finset KiwiLean.P6b.ExactWordInversion
noncomputable section

variable {k n : ℕ} {m : Fin k → ℕ}

private theorem slot_criterion {w : Interleaving m n} {a b : Fin k}
    {p : Fin (m a)} {T : Finset (Fin (m b))} (h : wordSlots w = fan m a b p T)
    (i : Fin (m a)) (j : Fin (m b)) :
    link m a b i j ∈ wordSlots w ↔ i = p ∧ j ∈ T := by
  rw [h,mem_fan]
  constructor
  · rintro ⟨l,hl,he⟩
    have hi : p = i := by
      unfold link at he
      split at he
      · exact eq_of_heq (Sigma.mk.inj (Prod.mk.inj he).1).2
      · exact eq_of_heq (Sigma.mk.inj (Prod.mk.inj he).2).2
    subst i
    exact ⟨rfl,link_injective m a b p he ▸ hl⟩
  · rintro ⟨rfl,hj⟩
    exact ⟨j,hj,rfl⟩

private theorem fan_right {w : Interleaving m n} {a b : Fin k}
    {p : Fin (m a)} {T : Finset (Fin (m b))} (h : wordSlots w = fan m a b p T)
    (hab : a < b) (ht : T.Nonempty) :
    p.val+1 = m a ∧ ∀ ⦃i j⦄, i ≤ j → j ∈ T → i ∈ T := by
  have inv (i : Fin (m a)) (j : Fin (m b)) :
      sorted w.property ⟨b,j⟩ < sorted w.property ⟨a,i⟩ ↔ i = p ∧ j ∈ T := by
    simpa only [link,hab,ite_true,mem_wordSlots,true_and] using slot_criterion h i j
  constructor
  · obtain ⟨j,hj⟩ := ht
    by_contra hn
    let i : Fin (m a) := ⟨p.val+1,by omega⟩
    have hi : p < i := Fin.lt_def.mpr (Nat.lt_succ_self _)
    have hh := (inv p j).mpr ⟨rfl,hj⟩
    exact hi.ne ((inv i j).mp (hh.trans (sorted_strict w.property a hi))).1.symm
  · intro i j hij hj
    have hh := (inv p j).mpr ⟨rfl,hj⟩
    exact ((inv p i).mp (((sorted_strict w.property b).monotone hij).trans_lt hh)).2

private theorem fan_left {w : Interleaving m n} {a b : Fin k}
    {p : Fin (m a)} {T : Finset (Fin (m b))} (h : wordSlots w = fan m a b p T)
    (hba : b < a) (ht : T.Nonempty) :
    p.val = 0 ∧ ∀ ⦃i j⦄, j ≤ i → j ∈ T → i ∈ T := by
  have inv (i : Fin (m a)) (j : Fin (m b)) :
      sorted w.property ⟨a,i⟩ < sorted w.property ⟨b,j⟩ ↔ i = p ∧ j ∈ T := by
    simpa only [link,hba.not_gt,ite_false,mem_wordSlots,hba,true_and] using slot_criterion h i j
  constructor
  · obtain ⟨j,hj⟩ := ht
    by_contra hn
    let i : Fin (m a) := ⟨0,by omega⟩
    have hi : i < p := Fin.lt_def.mpr (Nat.pos_of_ne_zero hn)
    have hh := (inv p j).mpr ⟨rfl,hj⟩
    exact hi.ne ((inv i j).mp ((sorted_strict w.property a hi).trans hh)).1
  · intro i j hij hj
    have hh := (inv p j).mpr ⟨rfl,hj⟩
    exact ((inv p i).mp (hh.trans_le ((sorted_strict w.property b).monotone hij))).2

theorem fan_unique (w v : Interleaving m n) (σ τ : Within m) (a b : Fin k)
    (p p' : Fin (m a)) (T T' : Finset (Fin (m b))) (hab : a ≠ b)
    (ht : T.Nonempty) (hcard : T.card = T'.card)
    (hw : wordSupport w σ = fan m a b p T) (hv : wordSupport v τ = fan m a b p' T') : w = v := by
  have hw' := fan_pullback hw
  have hv' := fan_pullback hv
  have ht' := ht.image (σ b).symm
  have hc : (T.image (σ b).symm).card = (T'.image (τ b).symm).card := by
    rw [card_image_of_injective _ (σ b).symm.injective,
      card_image_of_injective _ (τ b).symm.injective,hcard]
  have hu := card_pos.mp ((card_pos.mpr ht').trans_eq hc)
  apply wordSlots_injective
  rw [hw',hv']
  rcases lt_or_gt_of_ne hab with hh|hh
  · obtain ⟨ha,hb⟩ := fan_right hw' hh ht'
    obtain ⟨ha',hb'⟩ := fan_right hv' hh hu
    have h : (σ a).symm p = (τ a).symm p' := Fin.ext (by omega)
    rw [h,eq_lower_of_card hb hb' hc]
  · obtain ⟨ha,hb⟩ := fan_left hw' hh ht'
    obtain ⟨ha',hb'⟩ := fan_left hv' hh hu
    have h : (σ a).symm p = (τ a).symm p' := Fin.ext (ha.trans ha'.symm)
    rw [h,eq_upper_of_card hb hb' hc]

#print axioms fan_unique
end
end KiwiLean.P6b.Exact

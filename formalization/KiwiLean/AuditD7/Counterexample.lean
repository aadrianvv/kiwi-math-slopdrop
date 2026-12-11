import KiwiLean.AuditD7.Layers
import KiwiLean.AuditD7.SeedCert
import Mathlib.SetTheory.Cardinal.Finite

namespace KiwiLean.AuditD7

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
attribute [local irreducible] mat colRep GoodSeedRows
noncomputable section
open Classical

abbrev OtherLayer (L n : ℕ) :=
  {u : Pair L // LayerPred n u ∧ ¬ PackedLeading u.2}

theorem label_missing {L : ℕ} (B : Finset (Col L)) (hc : ChoiceSet B)
    (h : ¬ PackedLeading B) : ¬ AllMandatory ((colRep L).symm ⟨B,hc⟩) := by
  intro hp
  obtain ⟨q,hq⟩ := (allMandatoryEquiv L).surjective ⟨(colRep L).symm ⟨B,hc⟩,hp⟩
  have he : fullCode q.1 q.2 = (colRep L).symm ⟨B,hc⟩ := congrArg Subtype.val hq
  have hf := congrArg (colRep L) he
  rw [Equiv.apply_symm_apply] at hf
  exact h ⟨q.1,q.2,(congrArg Subtype.val hf).symm⟩

noncomputable def otherEmb (L n : ℕ) :
    OtherLayer L n ↪ (Finset (Fin 15) × {a : LabelCode L // ¬ AllMandatory a}) where
  toFun u := (u.val.1, ⟨(colRep L).symm ⟨u.val.2,minor_choice u.property.1.1⟩,
    label_missing _ _ u.property.2⟩)
  inj' := by
    intro u v h
    apply Subtype.ext
    refine Prod.ext (congrArg (fun p : Finset (Fin 15) × {a : LabelCode L // ¬ AllMandatory a} => p.1) h) ?_
    have ht := congrArg (fun p : Finset (Fin 15) × {a : LabelCode L // ¬ AllMandatory a} =>
      p.2.val) h
    exact congrArg Subtype.val ((colRep L).symm.injective ht)

theorem other_bound (L n : ℕ) :
    Fintype.card (OtherLayer L n) ≤ 2^15 * (3*((L+1)^5-L^5)) := by
  have h := Fintype.card_le_of_embedding (otherEmb L n)
  rwa [Fintype.card_prod, missing_mandatory_count, Fintype.card_finset, Fintype.card_fin] at h

theorem goodMarked_card (n : ℕ) (P : Finset (Fin 15) → Prop) :
    Fintype.card (GoodMarked n P) = ((GoodSeedRows n).filter P).card := by
  let e : GoodMarked n P ≃ ↥((GoodSeedRows n).filter P) :=
    Equiv.subtypeEquivRight (fun _ => (Finset.mem_filter).symm)
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

theorem nat_lead5 (L : ℕ) (P : Finset (Fin 15) → Prop) :
    Nat.card (LeadLayer L 5 P) = Nat.card (GoodMarked 5 P) * L^5 := by
  rw [← Nat.card_congr (lead5Equiv L P), Nat.card_prod, Nat.card_fun]
  simp

theorem nat_lead6 (L : ℕ) (P : Finset (Fin 15) → Prop) :
    Nat.card (LeadLayer L 6 P) = Nat.card (GoodMarked 6 P) * (L^5*2) := by
  rw [← Nat.card_congr (lead6Equiv L P), Nat.card_prod, Nat.card_prod, Nat.card_fun]
  simp

theorem nat_goodMarked (n : ℕ) (P : Finset (Fin 15) → Prop) [DecidablePred P] :
    Nat.card (GoodMarked n P) = ((GoodSeedRows n).filter P).card := by
  let e : GoodMarked n P ≃ ↥((GoodSeedRows n).filter P) :=
    Equiv.subtypeEquivRight (fun _ => (Finset.mem_filter).symm)
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))

theorem lead_bound (L n : ℕ) :
    Nat.card (LeadLayer L n (fun _ => True)) ≤ 952 * L^5 := by
  by_cases h5 : n = 5
  · subst n
    rw [nat_lead5, nat_goodMarked, Finset.filter_true_of_mem (by simp), slab_seed_5.1]
  by_cases h6 : n = 6
  · subst n
    rw [nat_lead6, nat_goodMarked, Finset.filter_true_of_mem (by simp), slab_seed_6.1]
    have h : 476 * (L^5 * 2) = 952 * L^5 := by ring
    exact h.le
  let : IsEmpty (LeadLayer L n (fun _ => True)) :=
    ⟨fun u => by
      obtain ⟨a,b,he⟩ := u.property.2.1
      have hh := packed_size u.property.1.1 he
      have hr := u.property.1.2
      cases b
      · exact h5 (hr.symm.trans hh)
      · exact h6 (hr.symm.trans hh)⟩
  simp

abbrev Layer (L n : ℕ) := {u : Pair L // LayerPred n u}

theorem rank_bound (L n : ℕ) :
    Nat.card (Layer L n) ≤ 952*L^5 + 2^15 * (3*((L+1)^5-L^5)) := by
  let e := Equiv.sumCompl (fun u : Layer L n => PackedLeading u.val.2)
  let e₁ : {u : Layer L n // PackedLeading u.val.2} ≃ LeadLayer L n (fun _ => True) :=
    { toFun := fun u => ⟨u.val.val, u.val.property, u.property, trivial⟩
      invFun := fun u => ⟨⟨u.val, u.property.1⟩, u.property.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : {u : Layer L n // ¬ PackedLeading u.val.2} ≃ OtherLayer L n :=
    { toFun := fun u => ⟨u.val.val, u.val.property, u.property⟩
      invFun := fun u => ⟨⟨u.val, u.property.1⟩, u.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_congr e₁, Nat.card_congr e₂]
  exact Nat.add_le_add (lead_bound L n) (by rw [Nat.card_eq_fintype_card]; exact other_bound L n)

def CrossLeft {L : ℕ} (u : Pair L) : Prop :=
  LayerPred 5 u ∧ PackedLeading u.2 ∧ 0 ∈ u.1

def CrossRight {L : ℕ} (u : Pair L) : Prop :=
  LayerPred 6 u ∧ PackedLeading u.2 ∧ 0 ∉ u.1

def Cross {L : ℕ} (u : Pair L) : Prop := CrossLeft u ∨ CrossRight u

theorem cross_minor {L : ℕ} {u : Pair L} (h : Cross u) : IsMinor u.1 u.2 := by
  rcases h with hl | hr
  · exact hl.1.1
  · exact hr.1.1

theorem cross_antichain {L : ℕ} {u v : Pair L}
    (hu : Cross u) (hv : Cross v) (hr : u.1 ⊆ v.1) (hc : u.2 ⊆ v.2) : u = v := by
  have hn := Finset.card_le_card hr
  by_cases he : u.1.card = v.1.card
  · have hh := (minor_card_eq (cross_minor hu)).symm.trans
      (he.trans (minor_card_eq (cross_minor hv)))
    exact Prod.ext (Finset.eq_of_subset_of_card_le hr he.ge)
      (Finset.eq_of_subset_of_card_le hc hh.ge)
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact (he (hu.1.2.trans hv.1.2.symm)).elim
  · exact (hv.2.2 (hr hu.2.2)).elim
  · have h1 := hu.1.2
    have h2 := hv.1.2
    omega
  · exact (he (hu.1.2.trans hv.1.2.symm)).elim

theorem cross_card (L : ℕ) :
    Nat.card {u : Pair L // Cross u} = 956 * L^5 := by
  have hd : Disjoint (CrossLeft (L := L)) CrossRight := by
    intro p hl hr u hu
    have h := (hl u hu).1.2.symm.trans (hr u hu).1.2
    omega
  let e : (LeadLayer L 5 (0 ∈ ·) ⊕ LeadLayer L 6 (0 ∉ ·)) ≃
      {u : Pair L // Cross u} :=
    (subtypeOrEquiv (CrossLeft (L := L)) CrossRight hd).symm
  rw [← Nat.card_congr e, Nat.card_sum, nat_lead5, nat_lead6,
    nat_goodMarked 5 (0 ∈ ·), nat_goodMarked 6 (0 ∉ ·), slab_seed_5.2]
  have hb := Finset.card_filter_add_card_filter_not (s := GoodSeedRows 6) (0 ∈ ·)
  rw [slab_seed_6.1, slab_seed_6.2] at hb
  have hn : ((GoodSeedRows 6).filter (0 ∉ ·)).card = 356 := by omega
  rw [hn]
  ring

theorem layer_gap (L : ℕ) (hL : 2^23 ≤ L) :
    952*L^5 + 2^15*(3*((L+1)^5-L^5)) < 956*L^5 := by
  have hn : 1 ≤ L := by omega
  have hpoly : (L+1)^5 = L^5 + (5*L^4+10*L^3+10*L^2+5*L+1) := by ring
  have hpow (d : ℕ) (hd : d ≤ 4) : L^d ≤ L^4 :=
    Nat.pow_le_pow_right (by omega) hd
  have hrest : 5*L^4+10*L^3+10*L^2+5*L+1 ≤ 31*L^4 := by
    have h0 := hpow 0 (by decide)
    have h1 := hpow 1 (by decide)
    have h2 := hpow 2 (by decide)
    have h3 := hpow 3 (by decide)
    simp only [pow_zero, pow_one] at h0 h1
    omega
  have hgap : 2^15*3*31*L^4 < 4*L^5 := by
    have hcoef : 2^15*3*31 < 4*L := by omega
    have hp : 0 < L^4 := Nat.pow_pos (by omega)
    calc
      _ < (4*L)*L^4 := Nat.mul_lt_mul_of_pos_right hcoef hp
      _ = _ := by ring
  rw [hpoly, Nat.add_sub_cancel_left]
  calc
    _ ≤ 952*L^5 + 2^15*(3*(31*L^4)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrest)) _
    _ < 952*L^5 + 4*L^5 := by simpa only [← mul_assoc] using Nat.add_lt_add_left hgap (952*L^5)
    _ = _ := by ring

/-- All rank layers of the explicit integer witness are smaller than its displayed antichain. -/
theorem determinant_minor_not_sperner (L : ℕ) (hL : 2^23 ≤ L) :
    (∀ n, Nat.card (Layer L n) < Nat.card {u : Pair L // Cross u}) ∧
    (∀ u v : Pair L, Cross u → Cross v → u.1 ⊆ v.1 → u.2 ⊆ v.2 → u = v) ∧
    (∀ u : Pair L, Cross u → IsMinor u.1 u.2) := by
  refine ⟨fun n => ?_, fun _ _ => cross_antichain, fun _ => cross_minor⟩
  rw [cross_card]
  exact (rank_bound L n).trans_lt (layer_gap L hL)

#print axioms determinant_minor_not_sperner
end
end KiwiLean.AuditD7

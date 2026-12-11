import KiwiLean.AuditD7.Replicate
import Mathlib.Data.Fintype.Powerset

import Mathlib.Tactic.FinCases
namespace KiwiLean.AuditD7

set_option maxHeartbeats 1600000

def fullCode {L : ℕ} (a : Fin 5 → Fin L) (b : Option (Fin 2)) : LabelCode L :=
  (fun j => some (a j), b)

theorem mem_type_image {L : ℕ} (p : LabelCode L) (i : Option (Fin 5)) :
    typeIndex i ∈ (colRep L p).val.image colTy ↔ (encodeCode L p i).isSome = true := by
  constructor
  · intro hm
    obtain ⟨⟨j,x⟩, hx, ht⟩ := Finset.mem_image.mp hm
    have he : j = i := typeIndex_injective ht
    subst j
    have h := (mem_pack (encodeCode L p) i x).1 hx
    simp [h]
  · intro hi
    let x := (encodeCode L p i).get hi
    have h : encodeCode L p i = some x := (Option.some_get hi).symm
    exact Finset.mem_image.mpr ⟨⟨i,x⟩, (mem_pack (encodeCode L p) i x).2 h, rfl⟩

def types5 : Finset (Fin 6) := Finset.univ.erase 5
def types6 : Finset (Fin 6) := Finset.univ

theorem image_fullCode_none {L : ℕ} (a : Fin 5 → Fin L) :
    (colRep L (fullCode a none)).val.image colTy = types5 := by
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change typeIndex none ∈ _ ↔ _
    rw [mem_type_image]
    simp [encodeCode, fullCode, types5, Option.isSome]
  · change typeIndex (some k) ∈ _ ↔ _
    rw [mem_type_image]
    have hn : k.castSucc ≠ (5 : Fin 6) := by
      intro h
      have hh := congrArg (fun z : Fin 6 => z.val) h
      change k.val = 5 at hh
      have hk := k.isLt
      omega
    simp [encodeCode, fullCode, types5, hn, Option.isSome]

theorem image_fullCode_some {L : ℕ} (a : Fin 5 → Fin L) (b : Fin 2) :
    (colRep L (fullCode a (some b))).val.image colTy = types6 := by
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change typeIndex none ∈ _ ↔ _
    rw [mem_type_image]
    simp [encodeCode, fullCode, types6, Option.isSome]
  · change typeIndex (some k) ∈ _ ↔ _
    rw [mem_type_image]
    simp [encodeCode, fullCode, types6, Option.isSome]

theorem types5_card : types5.card = 5 := by decide
theorem types6_card : types6.card = 6 := by decide


theorem types5_emb (j : Fin 5) : types5.orderEmbOfFin types5_card j = j.castSucc := by
  apply (congrFun (Finset.orderEmbOfFin_unique types5_card
    (f := Fin.castSucc) (fun k => by
      have hk : k.castSucc ≠ (5 : Fin 6) := fun h => by
        have h' : k.val = 5 := congrArg (fun z : Fin 6 => z.val) h
        have hk := k.isLt
        omega
      simp [types5, hk])
    (fun _ _ h => h)) j).symm

theorem types6_emb (j : Fin 6) : types6.orderEmbOfFin types6_card j = j := by
  exact (congrFun (Finset.orderEmbOfFin_unique types6_card (f := id)
    (fun k => Finset.mem_univ k) strictMono_id) j).symm

theorem minor5_iff_good {L : ℕ} {A : Finset (Fin 15)} (a : Fin 5 → Fin L)
    (hr : A.card = 5) : IsMinor A (colRep L (fullCode a none)).val ↔
      A ∈ GoodSeedRows 5 := by
  let B := colRep L (fullCode a none)
  have he : B.val.image colTy = types5 := image_fullCode_none a
  have hc : (B.val.image colTy).card = 5 := he ▸ types5_card
  have hcol (T : Finset (Fin 6)) (h : T = types5) (hT : T.card = 5) (j : Fin 5) :
      T.orderEmbOfFin hT j = j.castSucc := by subst T; exact types5_emb j
  rw [encoded_minorAt A B.val B.property hr hc]
  simp_rw [hcol _ he]
  simp only [GoodSeedRows, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, hr, and_self, true_and, seed_det_eq A hr (by decide : 5 ≤ 6)]
  rfl

theorem minor6_iff_good {L : ℕ} {A : Finset (Fin 15)} (a : Fin 5 → Fin L) (b : Fin 2)
    (hr : A.card = 6) : IsMinor A (colRep L (fullCode a (some b))).val ↔
      A ∈ GoodSeedRows 6 := by
  let B := colRep L (fullCode a (some b))
  have he : B.val.image colTy = types6 := image_fullCode_some a b
  have hc : (B.val.image colTy).card = 6 := he ▸ types6_card
  have hcol (T : Finset (Fin 6)) (h : T = types6) (hT : T.card = 6) (j : Fin 6) :
      T.orderEmbOfFin hT j = j := by subst T; exact types6_emb j
  rw [encoded_minorAt A B.val B.property hr hc]
  simp_rw [hcol _ he]
  simp only [GoodSeedRows, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, hr, and_self, true_and, seed_det_eq A hr (by decide : 6 ≤ 6)]
  rfl

#print axioms minor5_iff_good
#print axioms minor6_iff_good
end KiwiLean.AuditD7

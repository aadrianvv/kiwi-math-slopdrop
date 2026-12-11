import KiwiLean.AuditD7.Counts

namespace KiwiLean.AuditD7

set_option maxHeartbeats 1500000
noncomputable section
open Classical

abbrev Pair (L : ℕ) := Finset (Fin 15) × Finset (Col L)

def PackedLeading {L : ℕ} (B : Finset (Col L)) : Prop :=
  ∃ (a : Fin 5 → Fin L) (b : Option (Fin 2)), B = (colRep L (fullCode a b)).val

def LayerPred {L : ℕ} (n : ℕ) (u : Pair L) : Prop :=
  IsMinor u.1 u.2 ∧ u.1.card = n

abbrev LeadLayer (L n : ℕ) (P : Finset (Fin 15) → Prop) :=
  {u : Pair L // LayerPred n u ∧ PackedLeading u.2 ∧ P u.1}

abbrev GoodMarked (n : ℕ) (P : Finset (Fin 15) → Prop) :=
  {A : Finset (Fin 15) // A ∈ GoodSeedRows n ∧ P A}

theorem memGood_card {n : ℕ} {A : Finset (Fin 15)} (h : A ∈ GoodSeedRows n) : A.card = n :=
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2

theorem packed_size {L : ℕ} {u : Pair L} (h : IsMinor u.1 u.2)
    {a : Fin 5 → Fin L} {b : Option (Fin 2)}
    (he : u.2 = (colRep L (fullCode a b)).val) :
    u.1.card = if b.isSome then 6 else 5 := by
  have hc := minor_card_eq h
  have ht := Fintype.card_congr (colTypeEquiv u.2 (minor_choice h))
  have hi : u.2.card = (u.2.image colTy).card := by simpa only [Fintype.card_coe] using ht
  rw [hc, hi, he]
  cases b with
  | none => rw [image_fullCode_none]; exact types5_card
  | some b => rw [image_fullCode_some]; exact types6_card

theorem fullCode_eq {L : ℕ} {a d : Fin 5 → Fin L} {b e : Option (Fin 2)}
    (h : (colRep L (fullCode a b)).val = (colRep L (fullCode d e)).val) :
    a = d ∧ b = e := by
  have h' := (colRep L).injective (Subtype.ext h)
  exact ⟨funext (fun i => Option.some.inj (congrFun (congrArg Prod.fst h') i)), congrArg Prod.snd h'⟩

noncomputable def lead5Equiv (L : ℕ) (P : Finset (Fin 15) → Prop) :
    (GoodMarked 5 P × (Fin 5 → Fin L)) ≃ LeadLayer L 5 P :=
  Equiv.ofBijective
    (fun p => ⟨(p.1.val, (colRep L (fullCode p.2 none)).val),
      ⟨(minor5_iff_good p.2 (memGood_card p.1.property.1)).2 p.1.property.1,
        memGood_card p.1.property.1⟩, ⟨p.2,none,rfl⟩, p.1.property.2⟩)
    ⟨by
      intro p q hh
      have h := congrArg Subtype.val hh
      exact Prod.ext (Subtype.ext (congrArg (fun u : Pair L => u.1) h))
        (fullCode_eq (congrArg (fun u : Pair L => u.2) h)).1, by
      intro u
      obtain ⟨a,b,he⟩ := u.property.2.1
      have hs := packed_size u.property.1.1 he
      cases b with
      | none =>
        have hg := (minor5_iff_good a u.property.1.2).1 (he ▸ u.property.1.1)
        exact ⟨(⟨u.val.1,hg,u.property.2.2⟩,a), Subtype.ext (Prod.ext rfl he.symm)⟩
      | some b =>
        have hn := u.property.1.2
        simp only [Option.isSome_some, ite_true] at hs
        omega⟩

noncomputable def lead6Equiv (L : ℕ) (P : Finset (Fin 15) → Prop) :
    (GoodMarked 6 P × ((Fin 5 → Fin L) × Fin 2)) ≃ LeadLayer L 6 P :=
  Equiv.ofBijective
    (fun p => ⟨(p.1.val, (colRep L (fullCode p.2.1 (some p.2.2))).val),
      ⟨(minor6_iff_good p.2.1 p.2.2 (memGood_card p.1.property.1)).2 p.1.property.1,
        memGood_card p.1.property.1⟩,
      ⟨p.2.1,some p.2.2,rfl⟩, p.1.property.2⟩)
    ⟨by
      intro p q hh
      have h := congrArg Subtype.val hh
      have hc := fullCode_eq (congrArg (fun u : Pair L => u.2) h)
      exact Prod.ext (Subtype.ext (congrArg (fun u : Pair L => u.1) h))
        (Prod.ext hc.1 (Option.some.inj hc.2)), by
      intro u
      obtain ⟨a,b,he⟩ := u.property.2.1
      have hs := packed_size u.property.1.1 he
      cases b with
      | some b =>
        have hg := (minor6_iff_good a b u.property.1.2).1 (he ▸ u.property.1.1)
        exact ⟨(⟨u.val.1,hg,u.property.2.2⟩,a,b), Subtype.ext (Prod.ext rfl he.symm)⟩
      | none =>
        have hn := u.property.1.2
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hs
        omega⟩

theorem card_lead5 (L : ℕ) (P : Finset (Fin 15) → Prop) :
    Fintype.card (LeadLayer L 5 P) = Fintype.card (GoodMarked 5 P) * L^5 := by
  rw [← Fintype.card_congr (lead5Equiv L P)]
  simp

theorem card_lead6 (L : ℕ) (P : Finset (Fin 15) → Prop) :
    Fintype.card (LeadLayer L 6 P) = Fintype.card (GoodMarked 6 P) * (L^5 * 2) := by
  rw [← Fintype.card_congr (lead6Equiv L P)]
  simp

#print axioms card_lead5
#print axioms card_lead6
end
end KiwiLean.AuditD7

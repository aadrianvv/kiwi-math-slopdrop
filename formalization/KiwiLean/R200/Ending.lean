import KiwiLean.R209.CommonOrder

namespace KiwiLean.R200

open KiwiLean.R209

variable {A C D : Type*}

def EndingAgreement [LT C] [LT D] [LE C] [LE D]
    (left : A → C) (right : A → D) (a : A) (s : Finset A) : Prop :=
  OrderAgreement left right s ∧ a ∈ s ∧ ∀ x ∈ s, left x ≤ left a ∧ right x ≤ right a

noncomputable def endingSubsets [Fintype A] [LinearOrder C] [LinearOrder D]
    (left : A → C) (right : A → D) (a : A) : Finset (Finset A) := by
  classical
  exact Finset.univ.powerset.filter (EndingAgreement left right a)

noncomputable def endingLength [Fintype A] [LinearOrder C] [LinearOrder D]
    (left : A → C) (right : A → D) (a : A) : ℕ :=
  (endingSubsets left right a).sup Finset.card

theorem mem_endingSubsets [Fintype A] [LinearOrder C] [LinearOrder D]
    {left : A → C} {right : A → D} {a : A} {s : Finset A} :
    s ∈ endingSubsets left right a ↔ EndingAgreement left right a s := by
  classical
  simp [endingSubsets]

theorem endingLength_le [Fintype A] [LinearOrder C] [LinearOrder D]
    (left : A → C) (right : A → D) (a : A) :
    endingLength left right a ≤ commonOrderLength left right := by
  classical
  apply Finset.sup_le
  intro s hs
  exact card_le_commonOrderLength (mem_endingSubsets.mp hs).1

theorem singleton_endingAgreement [Fintype A] [LinearOrder C] [LinearOrder D]
    (left : A → C) (right : A → D) (a : A) : EndingAgreement left right a {a} := by
  refine ⟨?_, by simp, ?_⟩
  · intro x hx y hy
    simp only [Finset.mem_singleton] at hx hy
    subst x
    subst y
    simp
  · intro x hx
    simp only [Finset.mem_singleton] at hx
    subst x
    exact ⟨le_rfl, le_rfl⟩

theorem one_le_endingLength [Fintype A] [LinearOrder C] [LinearOrder D]
    (left : A → C) (right : A → D) (a : A) : 1 ≤ endingLength left right a := by
  classical
  have h : ({a} : Finset A).card ≤ endingLength left right a :=
    Finset.le_sup (f := Finset.card)
      (mem_endingSubsets.mpr (singleton_endingAgreement left right a))
  simpa using h

theorem exists_ending_with_max_card [Fintype A] [LinearOrder C] [LinearOrder D]
    (left : A → C) (right : A → D) (a : A) :
    ∃ s, EndingAgreement left right a s ∧ s.card = endingLength left right a := by
  classical
  obtain ⟨s, hs, size⟩ := Finset.exists_mem_eq_sup (endingSubsets left right a)
    ⟨{a}, mem_endingSubsets.mpr (singleton_endingAgreement left right a)⟩ Finset.card
  exact ⟨s, mem_endingSubsets.mp hs, size.symm⟩

theorem endingLength_strictMono [Fintype A] [LinearOrder C] [LinearOrder D]
    {left : A → C} {right : A → D} {a b : A}
    (hl : left a < left b) (hr : right a < right b) :
    endingLength left right a < endingLength left right b := by
  classical
  obtain ⟨s, hs, hsize⟩ := exists_ending_with_max_card left right a
  have hb : b ∉ s := by
    intro hb
    exact (not_le_of_gt hl) (hs.2.2 b hb).1
  have hins : EndingAgreement left right b (insert b s) := by
    refine ⟨?_, by simp, ?_⟩
    · intro x hx y hy
      rcases Finset.mem_insert.mp hx with hxb | hx <;> rcases Finset.mem_insert.mp hy with hyb | hy
      · subst x
        subst y
        simp
      · subst x
        have hly : ¬left b < left y := not_lt_of_ge ((hs.2.2 y hy).1.trans hl.le)
        have hry : ¬right b < right y := not_lt_of_ge ((hs.2.2 y hy).2.trans hr.le)
        simp [hly, hry]
      · subst y
        have hlx : left x < left b := (hs.2.2 x hx).1.trans_lt hl
        have hrx : right x < right b := (hs.2.2 x hx).2.trans_lt hr
        simp [hlx, hrx]
      · exact hs.1 x hx y hy
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨(hs.2.2 x hx).1.trans hl.le, (hs.2.2 x hx).2.trans hr.le⟩
  have hcard := Finset.le_sup (f := Finset.card) (mem_endingSubsets.mpr hins)
  change (insert b s).card ≤ endingLength left right b at hcard
  rw [Finset.card_insert_of_notMem hb, hsize] at hcard
  omega

end KiwiLean.R200

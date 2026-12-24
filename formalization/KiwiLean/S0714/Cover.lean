module

public import KiwiLean.S0714.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

namespace KiwiLean.S0714

open Elem

noncomputable section

variable {W : Type} [PartialOrder W]

@[simp] theorem elem_le_iff (a b : Elem W) : a ≤ b ↔ Elem.le a b := Iff.rfl

theorem x_covBy_base (a : W) : x a ⋖ base a := by
  constructor
  · simp [lt_iff_le_not_ge, elem_le_iff, Elem.le]
  · intro c h₁ h₂
    cases c <;> simp_all [Elem.le, elem_le_iff, lt_iff_le_not_ge]
    all_goals aesop

theorem x_covBy_y (a : W) : x a ⋖ y a := by
  constructor
  · simp [lt_iff_le_not_ge, elem_le_iff, Elem.le]
  · intro c h₁ h₂
    cases c <;> simp_all [Elem.le, elem_le_iff, lt_iff_le_not_ge]
    all_goals aesop

theorem y_covBy_z (a : W) : y a ⋖ z a := by
  constructor
  · simp [lt_iff_le_not_ge, elem_le_iff, Elem.le]
  · intro c h₁ h₂
    cases c <;> simp_all [Elem.le, elem_le_iff, lt_iff_le_not_ge]
    all_goals aesop

theorem base_covBy_z (a : W) : base a ⋖ z a := by
  constructor
  · simp [lt_iff_le_not_ge, elem_le_iff, Elem.le]
  · intro c h₁ h₂
    cases c <;> simp_all [Elem.le, elem_le_iff, lt_iff_le_not_ge]
    all_goals aesop

theorem hasse_x_adj (a : W) (b : Elem W) :
    (SimpleGraph.hasse (Elem W)).Adj (x a) b ↔ b = base a ∨ b = y a := by
  constructor
  · intro h
    change x a ⋖ b ∨ b ⋖ x a at h
    rcases h with h | h
    · cases b with
      | base b =>
          have hab : a ≤ b := h.1.le
          have heq : a = b := by
            by_contra hne
            apply h.2 (c := base a) (x_covBy_base a).1
            have hlt : a < b := lt_of_le_of_ne hab hne
            rw [lt_iff_le_not_ge]
            constructor
            · change a ≤ b
              exact le_of_lt hlt
            · change ¬b ≤ a
              exact not_le_of_gt hlt
          subst b
          exact Or.inl rfl
      | x b =>
          exfalso
          have heq : a = b := h.1.le
          apply (h.1).2
          change b = a
          exact heq.symm
      | y b =>
          have heq : a = b := h.1.le
          subst b
          exact Or.inr rfl
      | z b =>
          exfalso
          have hab : a ≤ b := h.1.le
          apply h.2 (c := base a) (x_covBy_base a).1
          simp [lt_iff_le_not_ge, elem_le_iff, Elem.le, hab]
    · exfalso
      cases b with
      | base b => exact h.1.le
      | x b => exact (h.1).2 (h.1).1.symm
      | y b => exact h.1.le
      | z b => exact h.1.le
  · rintro (rfl | rfl)
    · exact Or.inl (x_covBy_base a)
    · exact Or.inl (x_covBy_y a)

theorem hasse_y_adj (a : W) (b : Elem W) :
    (SimpleGraph.hasse (Elem W)).Adj (y a) b ↔ b = x a ∨ b = z a := by
  constructor
  · intro h
    change y a ⋖ b ∨ b ⋖ y a at h
    rcases h with h | h
    · cases b with
      | base b =>
          exfalso
          exact h.1.le
      | x b =>
          exfalso
          exact h.1.le
      | y b =>
          exfalso
          have heq : a = b := h.1.le
          exact (h.1).2 heq.symm
      | z b =>
          have heq : a = b := h.1.le
          subst b
          exact Or.inr rfl
    · cases b with
      | base b =>
          exfalso
          exact h.1.le
      | x b =>
          have heq : b = a := h.1.le
          subst b
          exact Or.inl rfl
      | y b =>
          exfalso
          exact (h.1).2 (h.1).1.symm
      | z b =>
          exfalso
          exact h.1.le
  · rintro (rfl | rfl)
    · exact Or.inr (x_covBy_y a)
    · exact Or.inl (y_covBy_z a)

theorem hasse_z_adj (a : W) (b : Elem W) :
    (SimpleGraph.hasse (Elem W)).Adj (z a) b ↔ b = base a ∨ b = y a := by
  constructor
  · intro h
    change z a ⋖ b ∨ b ⋖ z a at h
    rcases h with h | h
    · cases b with
      | base b =>
          exfalso
          exact h.1.le
      | x b =>
          exfalso
          exact h.1.le
      | y b =>
          exfalso
          exact h.1.le
      | z b =>
          exfalso
          have heq : a = b := h.1.le
          exact (h.1).2 heq.symm
    · cases b with
      | base b =>
          have hba : b ≤ a := h.1.le
          have heq : b = a := by
            by_contra hne
            apply h.2 (c := base a) ?_ (base_covBy_z a).1
            have hlt : b < a := lt_of_le_of_ne hba hne
            rw [lt_iff_le_not_ge]
            constructor
            · change b ≤ a
              exact le_of_lt hlt
            · change ¬a ≤ b
              exact not_le_of_gt hlt
          subst b
          exact Or.inl rfl
      | x b =>
          exfalso
          have hba : b ≤ a := h.1.le
          apply h.2 (c := base b) (x_covBy_base b).1
          simp [lt_iff_le_not_ge, elem_le_iff, Elem.le, hba]
      | y b =>
          have heq : b = a := h.1.le
          subst b
          exact Or.inr rfl
      | z b =>
          exfalso
          exact (h.1).2 (h.1).1.symm
  · rintro (rfl | rfl)
    · exact Or.inr (base_covBy_z a)
    · exact Or.inr (y_covBy_z a)

end

end KiwiLean.S0714

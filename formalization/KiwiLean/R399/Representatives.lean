import KiwiLean.R399.Saturation

/-!
# R399 §5: persistent columns

With a fixed linear order, refinement can add least representatives but
never removes one. Apart from mixed labels, a mismatch is visible on the
chosen representatives.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399

variable {V C : Type*} [Fintype V] [LinearOrder V]

def reps (P : V → C) := univ.filter fun x => ∀ y, P y = P x → x ≤ y

theorem mem_reps {P : V → C} {x : V} :
    x ∈ reps P ↔ ∀ y, P y = P x → x ≤ y := by
  simp [reps]

theorem reps_mono {P Q : V → C} (href : ∀ ⦃u v⦄, Q u = Q v → P u = P v) :
    reps P ⊆ reps Q := fun _ hx =>
  mem_reps.mpr fun y hy => mem_reps.mp hx y (href hy)

theorem exists_rep (P : V → C) (x : V) : ∃ y ∈ reps P, P y = P x := by
  let F := univ.filter fun y => P y = P x
  have hn : F.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have he : P (F.min' hn) = P x := (mem_filter.mp (F.min'_mem hn)).2
  exact ⟨F.min' hn,mem_reps.mpr fun y hy =>
    F.min'_le y (mem_filter.mpr ⟨mem_univ _,hy.trans he⟩),he⟩

theorem reps_card (P : V → C) : (reps P).card = (labels P).card := by
  have he : (reps P).image P = labels P := by
    ext c
    rw [mem_image,mem_labels]
    constructor
    · rintro ⟨x,_,hx⟩
      exact ⟨x,hx⟩
    · rintro ⟨x,rfl⟩
      exact exists_rep _ _
  rw [← he]
  exact (card_image_of_injOn fun x hx y hy h =>
    le_antisymm (mem_reps.mp hx y h.symm) (mem_reps.mp hy x h)).symm

theorem disagree_mono {R T : Type*} {row : R → T → Prop} {A B : Finset T}
    (h : A ⊆ B) (u v : R) : disagree row A u v ⊆ disagree row B u v :=
  fun _ hx => (mem_disagree _).mpr ⟨h ((mem_disagree _).mp hx).1,((mem_disagree _).mp hx).2⟩

/-- A mismatch unseen at the chosen representative has to occur on a
part crossed by at least one of the two rows. -/
theorem mismatch_le_reps {row : V → V → Prop} (hsym : ∀ u v, row u v = row v u)
    (P : V → C) (u v : V) :
    mismatch row P u v ≤ (disagree row (reps P) u v).card +
      (mixedParts row P (labels P) u).card + (mixedParts row P (labels P) v).card := by
  let D := (disagree row (reps P) u v).image P
  let M := mixedParts row P (labels P)
  have hc : touched row P u v ⊆ D ∪ M u ∪ M v := by
    intro c h
    obtain ⟨x,rfl,hx⟩ := (mem_touched _).mp h
    obtain ⟨y,hy,he⟩ := exists_rep P x
    have hl : P x ∈ labels P := mem_labels.mpr ⟨x,rfl⟩
    by_cases h' : row u y = row v y
    · by_cases hu : row x u = row y u
      · have hv : row x v ≠ row y v := by
          intro hv
          apply hx
          rw [hsym u x,hu,hsym y u,h',hsym v y,← hv,hsym x v]
        exact mem_union_right _ (mem_mixedParts.mpr ⟨hl,x,y,rfl,he,hv⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_mixedParts.mpr ⟨hl,x,y,rfl,he,hu⟩))
    · exact mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨y,(mem_disagree _).mpr ⟨hy,h'⟩,he⟩))
  exact (card_le_card hc).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right card_image_le _)) _))

end KiwiLean.R399

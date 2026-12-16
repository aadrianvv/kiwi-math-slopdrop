import KiwiLean.R399.Traces

/-!
# R399 §§5–6: higher-type labels and damping

At a transition A → S, P is the higher-type partition of A. We impose the
last damping criterion on all rows agreeing on S, so in particular on
the pairs in a common T₁(S)-part. No assumption on ties or representative
choices is part of the output.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399

variable {V C : Type*} [Fintype V] (row : V → V → Prop)

/-- The labels actually realized by a partition. -/
def labels (P : V → C) := univ.image P

/-- Labels containing at least one entry of the symmetric difference. -/
def touched (P : V → C) (u v : V) := (disagree row univ u v).image P

/-- The higher-type pseudometric, counting parts rather than vertices. -/
def mismatch (P : V → C) (u v : V) := (touched row P u v).card

/-- The properties of Tᵣ₊₁(A) used by simultaneous maintenance. -/
structure Refiner (P : Finset V → V → C) (b : ℕ) : Prop where
  refine : ∀ ⦃A B : Finset V⦄, A ⊆ B → ∀ ⦃x y⦄, P B x = P B y → P A x = P A y
  agree : ∀ ⦃A : Finset V⦄ ⦃x y⦄, P A x = P A y → Agree row A x y
  lower : ∀ A : Finset V, A.card ≤ (labels (P A)).card
  upper : ∀ A : Finset V, A.Nonempty → (labels (P A)).card ≤ b*A.card

/-- Output of predamping one level against a prescribed higher type. -/
structure Damped (P : V → C) (S : Finset V) (k H : ℕ) : Prop where
  cover : ∀ u, ∃ s ∈ S, mismatch row P u s ≤ 2*k^2 + 2*H
  close : ∀ u v, Agree row S u v → mismatch row P u v ≤ 8*k^2 + 2*H

theorem mem_labels {P : V → C} {c : C} : c ∈ labels P ↔ ∃ x, P x = c := by
  simp [labels]

theorem mem_touched {P : V → C} {u v : V} {c : C} :
    c ∈ touched row P u v ↔ ∃ x, P x = c ∧ row u x ≠ row v x := by
  simp only [touched,mem_image,mem_disagree,mem_univ,true_and]
  exact exists_congr fun _ => and_comm

theorem mismatch_self (P : V → C) (u : V) : mismatch row P u u = 0 := by
  simp [mismatch,touched,disagree]

theorem mismatch_comm (P : V → C) (u v : V) : mismatch row P u v = mismatch row P v u := by
  unfold mismatch
  congr 1
  ext c
  simp only [mem_touched,ne_comm]

theorem mismatch_triangle (P : V → C) (u v w : V) :
    mismatch row P u w ≤ mismatch row P u v + mismatch row P v w := by
  refine (card_le_card ?_).trans (card_union_le (touched row P u v) (touched row P v w))
  intro c hc
  obtain ⟨x,hx,h⟩ := (mem_touched _).mp hc
  by_cases hh : row u x = row v x
  · exact mem_union_right _ ((mem_touched _).mpr ⟨x,hx,hh ▸ h⟩)
  · exact mem_union_left _ ((mem_touched _).mpr ⟨x,hx,hh⟩)

end KiwiLean.R399

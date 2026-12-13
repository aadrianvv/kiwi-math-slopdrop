module

public import KiwiLean.R052.Growth

@[expose] public section

open Finset
namespace KiwiLean.R052

variable {α : Type*}

def Before (f : α → ℕ) (A B : Finset α) :=
  ∀ a ∈ A, ∀ b ∈ B, f a < f b

/-- A linear order compatible with hulls, together with preservation of extreme points. -/
structure OrderedHull [DecidableEq α] {P : Finset α} {q : ℕ} (H : Hull P q) (f : α → ℕ) : Prop where
  inj : Set.InjOn f (↑P : Set α)
  between : ∀ S ⊆ P, ∀ y ∈ H.cl S, ∃ a ∈ S, ∃ b ∈ S, f a ≤ f y ∧ f y ≤ f b
  extreme : ∀ S ⊆ P, ∀ x ∈ S, x ∉ H.cl (S.erase x) → x ∉ H.cl ((H.cl S).erase x)

/-- Swapping two blocks on one side of a cut does not change the hull on the other side. -/
structure Stable [DecidableEq α] {P : Finset α} {q : ℕ} (H : Hull P q) (f : α → ℕ)
    (U : Finset α) : Prop where
  left : ∀ A B z F, A ∪ B ∪ {z} ∪ F ⊆ U → Before f A B → Before f (A ∪ B) {z} →
    Before f {z} F → A.card = B.card → A.card ≤ q → F.card ≤ q →
    ∀ y, f z ≤ f y → (y ∈ H.cl (A ∪ F) ↔ y ∈ H.cl (B ∪ F))
  right : ∀ A B z F, A ∪ B ∪ {z} ∪ F ⊆ U → Before f B A → Before f {z} (A ∪ B) →
    Before f F {z} → A.card = B.card → A.card ≤ q → F.card ≤ q →
    ∀ y, f y ≤ f z → (y ∈ H.cl (A ∪ F) ↔ y ∈ H.cl (B ∪ F))

/-- Many points witnessed by small subsets across a cut and the same anchors. -/
def Across [DecidableEq α] {P : Finset α} {q : ℕ} (H : Hull P q) (X : Finset α) (m : ℕ) :=
  ∃ F A : Finset α, F.card ≤ q ∧ F ∪ A ⊆ X ∧
    ∃ Y ⊆ P, Y.card = m ∧ Disjoint (H.cl Y) (H.cl A) ∧
      ∀ y ∈ Y, ∃ T ⊆ A, T.card ≤ q ∧ y ∈ H.cl (T ∪ F)

end KiwiLean.R052

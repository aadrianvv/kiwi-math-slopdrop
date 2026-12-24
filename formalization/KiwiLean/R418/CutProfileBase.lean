import KiwiLean.R418.ExteriorRamsey

/-! The finite-order profiles of a singleton cut. Used independently by the
first-order mutual-indiscernibility bridge and the robust moving-marker test. -/
namespace KiwiLean.R418
open Finset
variable {α ι : Type*} [LinearOrder ι]

/-- The number of indices of an increasing list on the left of the cut. -/
noncomputable def leftCount (L : Set ι) {n : ℕ} (p : Fin n ↪o ι) : ℕ := by
  classical exact ((indexBlock p).filter (· ∈ L)).card

/-- The orbit formulation of the BL cut conclusion: fixing a singleton,
increasing lists in `J` of the same left count can be matched. -/
def CutProfileInvariant (G : Subgroup (Equiv.Perm α)) (I : ι → α) (y : α) (J L : Set ι) : Prop :=
  ∀ n (p q : Fin n ↪o ι), (∀ j, p j ∈ J) → (∀ j, q j ∈ J) → leftCount L p = leftCount L q →
    MatchOrbit G {y} (I ∘ p) (I ∘ q)

end KiwiLean.R418

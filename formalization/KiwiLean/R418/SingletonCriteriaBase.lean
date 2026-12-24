import KiwiLean.R418.ExteriorRamsey

/-! Literal singleton criteria on finite parameter sets and endless
ordered subsequences in a permutation action. Shared independently by
the contact proof and the direct finite-growth obstruction. -/
namespace KiwiLean.R418
variable {ι κ α : Type*} [LinearOrder ι] [LinearOrder κ]
def Endless (S : Set ι) : Prop := S.Nonempty ∧
  ∀ x ∈ S, (∃ z ∈ S, z < x) ∧ (∃ z ∈ S, x < z)

/-- Indiscernibility over an arbitrary set means over each *finite*
parameter subset, not matching by an automorphism fixing the entire set. -/
def IndiscOverSet (G : Subgroup (Equiv.Perm α)) (I : ι → α) (S : Set ι) (params : Set α) : Prop :=
  ∀ D : Finset α, (D : Set α) ⊆ params → OrbitIndiscernibleOn G I S D

/-- The singleton-specialized BL triviality on arbitrary endless
subsequences. Cofinite triviality alone would not justify this step. -/
def EndlessTrivial (G : Subgroup (Equiv.Perm α)) (I : ι → α) : Prop :=
  ∀ S : Set ι, Endless S → ∀ D : Finset α, (∀ x ∈ D, OrbitIndiscernibleOn G I S {x}) → OrbitIndiscernibleOn G I S D

/-- Two mutually indiscernible sequences are not both broken by a singleton. -/
def NoDoubleBreak (G : Subgroup (Equiv.Perm α)) (I : ι → α) (J : κ → α) : Prop :=
  ∀ (T : Set ι) (S : Set κ), Endless T → Endless S → IndiscOverSet G I T (J '' S) →
    IndiscOverSet G J S (I '' T) → ∀ y, OrbitIndiscernibleOn G I T {y} ∨ OrbitIndiscernibleOn G J S {y}

end KiwiLean.R418

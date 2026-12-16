import KiwiLean.R412.GuessExpectation

/-!
# R412: the selected output is truthful and never worse than a true guess

The implication is for every finished prefix, not merely almost
surely or in expectation. A terminal rejection at an incorrect
guess is permitted and cannot discard a completed good offer.
-/

set_option autoImplicit false
namespace KiwiLean.R412.PrivateGrid.Arena

variable {I A : Type*} {B : I → Type*}
    (f : ∀ i, B i → Guarded (Offer A)) {l : List I} {n : ℕ} {w : Fin n → ∀ i, B i}

theorem source {z : Offer A} (hz : read f l n w = some (some z)) :
    ∃ i ∈ l, ∃ j, f i (w j i) = some (some z) := by
  rw [read_eq] at hz
  obtain ⟨i,hi,hu⟩ := origin _ _ hz
  exact ⟨i,hi,first_at (w := fun j => w j i) hu⟩

theorem witness {i : I} (hi : i ∈ l) {K : ℝ}
    (good : ∀ u, f i u ≠ none → ∃ z, f i u = some (some z) ∧ (z.2:ℝ) ≤ K)
    (h : read f l n w ≠ none) :
    ∃ z, read f l n w = some (some z) ∧ (z.2:ℝ) ≤ K := by
  rw [read_eq] at h ⊢
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp (show round f n w i ≠ none from
    fun h₀ => h ((pending ..).mpr ⟨i,hi,h₀⟩))
  obtain ⟨j,hj⟩ := first_at (w := fun j => w j i) hb
  obtain ⟨a,ha,ha'⟩ := good (w j i) (by rw [hj]; simp)
  have he : b = some a := Option.some.inj (hj.symm.trans ha)
  obtain ⟨z,hz,hz'⟩ := selected_le _ hi (hb.trans (congrArg some he)) h
  exact ⟨z,hz,(Rat.cast_le.mpr hz').trans ha'⟩

theorem complete {i : I} (hi : i ∈ l) {K : ℝ}
    (good : ∀ u, f i u ≠ none → ∃ z, f i u = some (some z) ∧ (z.2:ℝ) ≤ K)
    {Valid : Offer A → Prop} (sound : ∀ j ∈ l, ∀ u z, f j u = some (some z) → Valid z)
    (h : read f l n w ≠ none) :
    ∃ z, read f l n w = some (some z) ∧ Valid z ∧ (z.2:ℝ) ≤ K := by
  obtain ⟨z,hz,hz'⟩ := witness f hi good h
  obtain ⟨j,hj,t,ht⟩ := source f hz
  exact ⟨z,hz,sound j hj _ _ ht,hz'⟩

#print axioms source
#print axioms complete
end KiwiLean.R412.PrivateGrid.Arena

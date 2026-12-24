module

public import KiwiLean.R192.MixedDiscriminantPermutation
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

/-! # Loewner monotonicity of the actual mixed discriminant -/

namespace KiwiLean.R192.MixedDiscriminantPositivity

open Matrix RankOneMixedDiscriminant MixedDiscriminantPermutation
open scoped BigOperators
noncomputable section

variable {n : ℕ}

abbrev Slot (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def slotLinear (A : Fin n → Slot n) (k : Fin n) : Slot n →ₗ[ℝ] ℝ where
  toFun B := unnormalizedMixed (Function.update A k B)
  map_add' := unnormalizedMixed_update_add A k
  map_smul' t B := unnormalizedMixed_update_smul A k t B

theorem unnormalizedMixed_update_sum {ι : Type*} (s : Finset ι) (A : Fin n → Slot n)
    (k : Fin n) (B : ι → Slot n) :
    unnormalizedMixed (Function.update A k (∑ i ∈ s, B i)) =
      ∑ i ∈ s, unnormalizedMixed (Function.update A k (B i)) :=
  map_sum (slotLinear A k) B s

theorem unnormalizedMixed_nonneg_of_posSemidef (A : Fin n → Slot n)
    (hA : ∀ i, (A i).PosSemidef) : 0 ≤ unnormalizedMixed A := by
  classical
  suffices key : ∀ (s : Finset (Fin n)) (B : Fin n → Slot n),
      (∀ i ∈ s, (B i).PosSemidef) →
      (∀ i ∉ s, ∃ v : Fin n → ℝ, B i = vecMulVec v (star v)) →
      0 ≤ unnormalizedMixed B from
    key Finset.univ A (fun i _ => hA i) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro B _ hB
    choose v hv using fun i => hB i (Finset.notMem_empty i)
    let V : Slot n := fun i j => v j i
    have hBR : B = rankOneSlots V := by
      funext k
      rw [hv k]
      ext i j
      simp [rankOneSlots, V, vecMulVec_apply]
    rw [hBR, unnormalizedMixed_rankOne]
    positivity
  | insert k s hk ih =>
    intro B hp hr
    obtain ⟨m, v, hv⟩ := posSemidef_iff_eq_sum_vecMulVec.mp (hp k (Finset.mem_insert_self k s))
    have hu : Function.update B k (B k) = B := by ext i j l; by_cases hi : i = k <;> simp [hi]
    rw [← hu, hv, unnormalizedMixed_update_sum]
    apply Finset.sum_nonneg
    intro a _
    apply ih
    · intro i hi
      have hik : i ≠ k := fun e => hk (e ▸ hi)
      simpa [Function.update_of_ne hik] using hp i (Finset.mem_insert_of_mem hi)
    · intro i hi
      by_cases hik : i = k
      · subst i
        exact ⟨v a, by simp⟩
      · obtain ⟨w, hw⟩ := hr i (by simpa [hik] using hi)
        exact ⟨w, by simpa [Function.update_of_ne hik] using hw⟩

theorem unnormalizedMixed_update_mono (A : Fin n → Slot n) (k : Fin n) (B C : Slot n)
    (hA : ∀ i ≠ k, (A i).PosSemidef) (hDiff : (C - B).PosSemidef) :
    unnormalizedMixed (Function.update A k B) ≤
      unnormalizedMixed (Function.update A k C) := by
  have hnonneg := unnormalizedMixed_nonneg_of_posSemidef (Function.update A k (C - B))
    (fun i => by
      by_cases h : i = k
      · subst i
        simpa using hDiff
      · simpa [Function.update_of_ne h] using hA i h)
  conv_rhs => rw [show C = B + (C - B) by abel, unnormalizedMixed_update_add]
  linarith

end

end KiwiLean.R192.MixedDiscriminantPositivity

module
public import KiwiLean.P3aMixedAssembly
public import KiwiLean.P3aDigitTiling
public import KiwiLean.P3aRadix
/-! The mixed-radix count for independent covers in the slots of a base. -/
@[expose] public section
namespace KiwiLean.P3a
open Finset

theorem mixed_count_of_radix {σ ι : Type*} [Fintype σ] [Fintype ι]
    {q : σ → ℕ} {b : ℕ} (hq : ∀ s, 1 < q s)
    (place : σ → ℕ) (mix : (σ → ℕ) ≃ ℕ)
    (hmix : ∀ x, mix x = ∑ s, place s * recode b (hq s) (x s))
    {shift : ι → ℕ} {T : σ → Set ℕ} (C : ∀ s, DigitCover shift (T s)) :
    ∃ N, ∀ n ≥ N,
      repCount (fun i => b^shift i) (mixedSet mix (fun s => digitSet (q s) (T s))) n =
        ∏ s, (q s) ^ Fintype.card (ExtraSlot (C s)) := by
  classical
  let S (s : σ) := digitSet (q s) (T s)
  let E (s : σ) := ExtraSlot (C s) → Fin (q s)
  let e : ∀ s, Inputs (S s) ι ≃ ℕ × E s := fun s => digitSplit (C s) (hq s)
  let cost (xs : ∀ s, E s) := ∑ s, place s * weightedExtraCost (C s) b (xs s)
  have he := mixedSplit_sum mix S e (fun i => b^shift i) place (fun s => recode b (hq s))
    (fun s => weightedExtraCost (C s) b) hmix (fun s => digitSplit_recode (C s) (hq s) b)
  refine ⟨extraOnset cost, fun n hn => ?_⟩
  simpa [E, Fintype.card_pi] using repCount_factorized_eventually (mixedSplit mix S e) cost he hn

end KiwiLean.P3a

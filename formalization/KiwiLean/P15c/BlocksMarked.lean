import KiwiLean.P15c.Blocks
import KiwiLean.P15c.Marking

/-! Composition of the block selection and marking steps, §§1–2. -/

namespace KiwiLean.P15c
open Submodule

/-- Select centered blocks and a small set of marked positions for which
the independence and disjointness conclusions hold simultaneously. -/
theorem exists_marked_blocks {F E : Type} [Field F] [AddCommGroup E] [Module F E]
    {s m t K L : ℕ} {c : Fin s → ℕ → E} (h : PrefixIndependent F c m t)
    (hs : 3 ≤ s) (hk : 0 < K) (hl : 0 < L) (hm : s * (t + s * (K * L)) ≤ m) :
    ∃ (start : Fin s → ℕ) (M : Finset (Fin s × Fin L)),
      (∀ j, 1 ≤ start j ∧ start j + L ≤ m + 1) ∧
      (∑ j, (start j + L / 2)) = m + 1 ∧ K * M.card ≤ (s + 1) * L ∧
      let family := fun p : Fin s × Fin L ↦ c p.1 (start p.1 + p.2.val)
      let free := fun p : ↥((M : Set (Fin s × Fin L))ᶜ) ↦ family p
      LinearIndependent F free ∧ ∀ T : Finset (Fin s × Fin L), T ⊆ M → T.card ≤ s →
        Disjoint (span F (Set.range free)) (span F (Set.range fun i : T ↦ family i)) := by
  obtain ⟨start, hp, hsum, hr⟩ := exists_blocks h hs hk hl hm
  obtain ⟨M, hM, hi, hd⟩ := exists_marked F
    (fun p : Fin s × Fin L ↦ c p.1 (start p.1 + p.2.val)) s
  refine ⟨start, M, hp, hsum, (Nat.mul_le_mul_left K hM).trans ?_, hi, hd⟩
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ hr

end KiwiLean.P15c

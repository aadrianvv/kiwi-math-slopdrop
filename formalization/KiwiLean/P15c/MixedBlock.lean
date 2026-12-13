import KiwiLean.P15c.Mixed
import KiwiLean.P15c.DigitsBox

/-! The multilinear estimate for the actual reference boxes. -/

namespace KiwiLean.P15c
open Finset Module Submodule

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Fintype V]
    {s q m L : ℕ} [NeZero q] {D : ℝ}

/-- Equation (3) for arbitrary digit relabelings. Here `D` bounds the
unnormalized discrepancy of each reference box. -/
theorem mixed_bound (c : Fin s → ℕ → Dual F V) (σ : (Fin s × ℕ) → F ≃ Fin q)
    (start : Fin s → ℕ) (M : Finset (Fin s × Fin L)) (G : Fin s → Finset ℕ)
    (hstart : ∀ j, 1 ≤ start j ∧ start j + L ≤ m + 1)
    (hu : LinearIndependent F (fun i : ↥((M : Set (Fin s × Fin L))ᶜ) =>
      c i.val.1 (start i.val.1 + i.val.2.val)))
    (hd : ∀ T : Finset (Fin s × Fin L), T ⊆ M → T.card ≤ s →
      Disjoint (span F (Set.range fun i : ↥((M : Set (Fin s × Fin L))ᶜ) =>
        c i.val.1 (start i.val.1 + i.val.2.val)))
        (span F (Set.range fun i : T => c i.val.1 (start i.val.1 + i.val.2.val))))
    (hG : ∀ j, ∀ r ∈ G j, ∃ l : Fin L, (j,l) ∉ M ∧ start j + l.val = r)
    (h : ∀ x : V, |boxError (digitalPoint m c σ) ((q:ℝ)^m)
      (fun j => digitalPoint (start j-1) c σ x j)
      (fun j => digitalPoint (start j+L-1) c σ x j)| ≤ D)
    (z : Fin s → ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∀ j, ∀ r ∈ G j, ‖z j r‖ ≤ B) :
    ‖∑ r ∈ Fintype.piFinset G, (firstError m c q r : ℂ) * ∏ j, z j (r j)‖ ≤
      8^s * D * B^s := by
  let pos (p : Fin s × Fin L) := (p.1, start p.1 + p.2.val)
  let d : Fin q := ⟨q-1, by have := NeZero.pos q; omega⟩
  let I (j : Fin s) := Ico (start j) (start j + L)
  refine weighted_of_subsets (mixed_subset_bound (pos := pos) (M := M)
    (c := c) (σ := σ) (Φ := digitTerm m c σ) (I := I) hu hd ?_ ?_ ?_ d ?_ ?_ ?_) z B hB hz
  · intro j r hr
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hr
    exact ⟨(j, ⟨r - start j, by omega⟩), Prod.ext rfl (Nat.add_sub_of_le h₁)⟩
  · intro j r hr
    obtain ⟨l,_,rfl⟩ := hG j r hr
    exact mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left l.isLt _⟩
  · intro j r hr
    obtain ⟨l,hl,rfl⟩ := hG j r hr
    exact ⟨(j,l),hl,rfl⟩
  · rintro r y ⟨j,hj⟩
    exact digitTerm_zero m c σ r y j hj
  · exact fun r => digitTerm_max m c σ r d rfl
  · intro x
    rw [← boxError_eq_digitTerm m c σ start L (fun j => (hstart j).1)
      (fun j => (hstart j).2)]
    exact h x

/-- Lift an unmarked absolute position to its index in the block. -/
theorem unmarked_lift (start : Fin s → ℕ) (M : Finset (Fin s × Fin L)) :
    ∀ j, ∀ r ∈ (Ico (start j) (start j+L)).filter
      (fun r => ∀ p ∈ M, (p.1,start p.1 + p.2.val) ≠ (j,r)),
      ∃ l : Fin L, (j,l) ∉ M ∧ start j + l.val = r := by
  intro j r hr
  obtain ⟨hr, hM⟩ := mem_filter.mp hr
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hr
  let l : Fin L := ⟨r - start j, by omega⟩
  have he : start j + l.val = r := Nat.add_sub_of_le h₁
  exact ⟨l, fun hm => hM (j,l) hm (Prod.ext rfl he), he⟩

end KiwiLean.P15c

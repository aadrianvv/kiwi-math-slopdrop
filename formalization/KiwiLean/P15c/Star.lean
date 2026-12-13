import KiwiLean.P15c.SequenceResults

/-! The unnormalized star discrepancy of an indexed family of points. -/

namespace KiwiLean.P15c
open Finset

variable {V : Type} [Fintype V] {s : ℕ}

/-- The supremum of the absolute errors of all anchored half-open boxes.
Indexing the points by V retains multiplicities. -/
noncomputable def star (P : V → Fin s → ℝ) : ℝ :=
  sSup {z : ℝ | ∃ a : Fin s → ℝ, (∀ j, 0 ≤ a j) ∧ (∀ j, a j ≤ 1) ∧
    z = |(∑ x : V, ∏ j, if P x j < a j then (1:ℝ) else 0) -
      (Fintype.card V : ℝ) * ∏ j, a j|}

/-- The actual count and the expected count both lie between zero and
the number of points, so the set defining the supremum is bounded. -/
theorem star_bound (P : V → Fin s → ℝ) : StarBound P (Fintype.card V) (star P) := by
  intro a ha hb
  refine le_csSup ?_ ⟨a, ha, hb, rfl⟩
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro _ ⟨b, hb₀, hb₁, rfl⟩
  let f (x : V) (j : Fin s) : ℝ := if P x j < b j then 1 else 0
  have hf (x : V) (j : Fin s) : 0 ≤ f x j := by unfold f; split <;> norm_num
  have hc₀ : 0 ≤ ∑ x, ∏ j, f x j :=
    sum_nonneg fun x _ => prod_nonneg fun j _ => hf x j
  have hc₁ : ∑ x, ∏ j, f x j ≤ (Fintype.card V : ℝ) := by
    calc
      _ ≤ ∑ _x : V, (1 : ℝ) := sum_le_sum fun x _ =>
        prod_le_one₀ (fun j _ => hf x j) (fun j _ => by unfold f; split <;> norm_num)
      _ = _ := by simp
  have hv₀ : 0 ≤ ∏ j, b j := prod_nonneg fun j _ => hb₀ j
  have hv₁ : ∏ j, b j ≤ 1 := prod_le_one₀ (fun j _ => hb₀ j) (fun j _ => hb₁ j)
  have hn := Nat.cast_nonneg (α := ℝ) (Fintype.card V)
  change |(∑ x, ∏ j, f x j) - (Fintype.card V : ℝ) * ∏ j, b j| ≤ _
  exact abs_le.mpr ⟨by linarith only [hc₀, mul_le_mul_of_nonneg_left hv₁ hn],
    by linarith only [hc₁, mul_nonneg hn hv₀]⟩

end KiwiLean.P15c

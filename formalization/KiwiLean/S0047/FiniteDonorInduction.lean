import KiwiLean.S0047.FiniteDonorRectangles
import KiwiLean.S0047.FiniteResidualFive

/-! Strong induction lets every active earlier donor participate in
a transfer. The residual test retains the earlier first-row and
triangular strips and excludes the full catalogue of rectangles. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape

theorem solve_prior {k : ℕ} (kl : 6 ≤ k)
    (base : ∀ i : Fin 55, 5 ≤ i.val → i.val ≤ k → Solved i)
    (next : ∀ s : Fin 49, k < (stripIndex s).val → Active (stripIndex s) →
      Prior (stripIndex s) → Narrow (stripIndex s) (stripGap s)) :
    ∀ i : Fin 55, 5 ≤ i.val → Active i → Solved i := by
  suffices H : ∀ d : ℕ, ∀ i : Fin 55, i.val = d → 5 ≤ i.val → Active i → Solved i from
    fun i => H i.val i rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i eq lo active
    by_cases small : i.val ≤ k
    · exact base i lo small
    let s : Fin 49 := ⟨i.val-6,by omega⟩
    have I : stripIndex s = i := Fin.ext (Nat.sub_add_cancel (by omega : 6 ≤ i.val))
    rw [←I] at active ⊢
    have prior : Prior (stripIndex s) := by
      intro j low earlier
      exact ih j.val (by omega) j rfl low
    have A := prior (stripDonor s) (donor_min s (by dsimp only [s];omega))
      (strip_data_ok s).1 (donors s)
    exact strip_step s (A _) (next s (by omega) active prior)

def ShiftResidual (k : ℕ) : Prop :=
  ∀ s : Fin 49, k < (stripIndex s).val → Active (stripIndex s) →
    ∀ (a : Tableau ((stripIndex s).val+10) (finiteSource (stripIndex s)))
      {μ : YoungDiagram} (t : Tableau ((stripIndex s).val+10) μ),
    ExteriorRequired μ → 3 ≤ μ.colLen 0 → (13 ≤ (stripIndex s).val → 5 ≤ μ.colLen 0) →
    μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s →
    (∀ p : Fin 23, triIndex p = stripIndex s → μ.rowLen 0 < max 2 (μ.rowLen 1)+triGap p) →
    ¬ HasShift (stripIndex s) μ → AvoidsRectangles (stripIndex s) μ →
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem narrow_shifted {k : ℕ} (rest : ShiftResidual k) (s : Fin 49)
    (above : k < (stripIndex s).val) (active : Active (stripIndex s))
    (prior : Prior (stripIndex s)) : Narrow (stripIndex s) (stripGap s) := by
  apply narrow_of_interior
  intro a μ t req height thin small
  by_cases H : HasShift (stripIndex s) μ
  · have B := shifted_of_prior prior t H
    exact ⟨(B true).2 _ _ t,(B false).2 _ _ t⟩
  by_cases tall : 13 ≤ (stripIndex s).val → 5 ≤ μ.colLen 0
  · exact rest s above active a t req height tall thin small H (avoids_of_no_shift H)
  push Not at tall
  have B : Both (finiteSource (stripIndex s)) μ := by
    by_cases three : μ.colLen 0 = 3
    · exact triple_complete s tall.1 t three thin
    exact four_boundary s active tall.1 t (by omega) thin
  exact ⟨(B true).2 _ _ t,(B false).2 _ _ t⟩

theorem from_shift_residual {k : ℕ} (kl : 6 ≤ k)
    (base : ∀ i : Fin 55, 5 ≤ i.val → i.val ≤ k → Solved i)
    (rest : ShiftResidual k) (n : ℕ) (hn : 15 ≤ n) : Goal n := by
  by_cases high : 65 ≤ n
  · exact split_square_from_sixty_five n high
  by_cases special : n = 36 ∨ n = 45 ∨ n = 55
  · exact outside_active special
  let i : Fin 55 := ⟨n-10,by omega⟩
  have E : i.val+10 = n := Nat.sub_add_cancel (by omega)
  have active : Active i := by unfold Active;omega
  have H := solve_prior kl base (narrow_shifted rest) i (by omega) active
  rw [←E]
  exact ⟨_,_,H (canonicalTableau _ (finiteSource_card i))⟩

theorem from_shifted_twenty_one (rest : ShiftResidual 11) (n : ℕ) (hn : 15 ≤ n) : Goal n :=
  from_shift_residual (by decide) base21 rest n hn

#print axioms narrow_shifted
#print axioms from_shifted_twenty_one
end
end KiwiLean.S0047.FiniteCore

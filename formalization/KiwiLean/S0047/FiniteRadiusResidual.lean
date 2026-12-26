import KiwiLean.S0047.FiniteRadiusDonor
import KiwiLean.S0047.FiniteRadiusFour
import KiwiLean.S0047.FiniteSixtyOne

/-! The remaining tests have height at least seven. No odd degree
above 55 occurs in the tests or needs an alternate witness as a donor. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 1500000

def RadiusResidual (k : ℕ) : Prop :=
  ∀ s : Fin 49, k < (stripIndex s).val → Eligible (stripIndex s) → (stripIndex s).val+10 ≠ 61 →
    ∀ (a : Tableau ((stripIndex s).val+10) (finiteSource (stripIndex s)))
      {μ : YoungDiagram} (t : Tableau ((stripIndex s).val+10) μ),
    ExteriorRequired μ → 7 ≤ μ.colLen 0 → μ.colLen 0 ≤ (stripIndex s).val+6 →
    μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s →
    (∀ p : Fin 23, triIndex p = stripIndex s → μ.rowLen 0 < max 2 (μ.rowLen 1)+triGap p) →
    ¬ HasTransfer (stripIndex s) μ → AvoidsRectangles (stripIndex s) μ →
    AvoidsRoutes (stripIndex s) μ →
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem narrow_eligible {k : ℕ} (start : 15 ≤ k) (rest : RadiusResidual k)
    (s : Fin 49) (above : k < (stripIndex s).val) (eligible : Eligible (stripIndex s))
    (ordinary : (stripIndex s).val+10 ≠ 61)
    (prior : ∀ j : Fin 55, 5 ≤ j.val → j.val < (stripIndex s).val → Eligible j → Solved j) :
    Narrow (stripIndex s) (stripGap s) := by
  apply narrow_of_interior
  intro a μ t req height thin small
  have large : 13 ≤ (stripIndex s).val := by omega
  suffices Both (finiteSource (stripIndex s)) μ from
    ⟨(this true).2 _ _ t,(this false).2 _ _ t⟩
  by_cases three : μ.colLen 0 = 3
  · exact triple_complete s large t three thin
  by_cases four : μ.colLen 0 = 4
  · exact four_boundary s eligible.1 large t four thin
  by_cases five : μ.colLen 0 = 5
  · exact five_boundary s eligible.1 large t five thin
  by_cases six : μ.colLen 0 = 6
  · exact finite_six_rows s eligible.1 (by omega) t six thin
  by_cases tall : (stripIndex s).val+7 ≤ μ.colLen 0
  · exact finite_third_tall large t req tall
  by_cases path : HasTransfer (stripIndex s) μ
  · exact transfer_of_eligible prior t path
  have H := rest s above eligible ordinary a t req (by omega) (by omega) thin small path
    (no_rectangle_catalogue path) (no_route_catalogue path)
  intro q
  exact Occurs.from_one a t (by cases q <;> first | exact H.1 | exact H.2)

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem solve_eligible {k : ℕ} (start : 15 ≤ k)
    (base : ∀ i : Fin 55, 5 ≤ i.val → i.val ≤ k → Solved i)
    (rest : RadiusResidual k) : ∀ i : Fin 55, 5 ≤ i.val → Eligible i → Solved i := by
  suffices H : ∀ d : ℕ, ∀ i : Fin 55, i.val = d → 5 ≤ i.val → Eligible i → Solved i from
    fun i => H i.val i rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i eq lo eligible
    by_cases small : i.val ≤ k
    · exact base i lo small
    by_cases special : i.val+10 = 61
    · have E : i = 51 := by omega
      subst i
      exact SixtyOne.degree_61_optimal
    let s : Fin 49 := ⟨i.val-6,by omega⟩
    have I : stripIndex s = i := Fin.ext (Nat.sub_add_cancel (by omega : 6 ≤ i.val))
    rw [←I] at eligible ⊢
    have prior : ∀ j : Fin 55, 5 ≤ j.val → j.val < (stripIndex s).val → Eligible j → Solved j := by
      intro j low earlier
      exact ih j.val (by omega) j rfl low
    have A := prior (stripDonor s) (donor_min s (by dsimp only [s];omega))
      (strip_data_ok s).1 (strip_eligible s)
    exact strip_step s (A _) (narrow_eligible start rest s (by omega) eligible (by omega) prior)

theorem from_radii {k : ℕ} (start : 15 ≤ k)
    (base : ∀ i : Fin 55, 5 ≤ i.val → i.val ≤ k → Solved i)
    (rest : RadiusResidual k) (n : ℕ) (hn : 15 ≤ n) : Goal n := by
  by_cases high : 65 ≤ n
  · exact split_square_from_sixty_five n high
  by_cases special : n = 36 ∨ n = 45 ∨ n = 55
  · exact outside_active special
  by_cases odds : n = 57 ∨ n = 59 ∨ n = 63
  · rcases odds with rfl|rfl|rfl
    · exact Radius.degree57
    · exact Radius.degree59
    · exact Radius.degree63
  let i : Fin 55 := ⟨n-10,by omega⟩
  have E : i.val+10 = n := Nat.sub_add_cancel (by omega)
  have eligible : Eligible i := by unfold Eligible Active;omega
  have H := solve_eligible start base rest i (by omega) eligible
  rw [←E]
  exact ⟨_,_,H (canonicalTableau _ (finiteSource_card i))⟩

theorem from_radii_twenty_five (rest : RadiusResidual 15) (n : ℕ) (hn : 15 ≤ n) : Goal n :=
  from_radii (by decide) base25 rest n hn

#print axioms from_radii_twenty_five
end
end KiwiLean.S0047.FiniteCore

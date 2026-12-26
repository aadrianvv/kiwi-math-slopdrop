import KiwiLean.S0047.FiniteDonorReach
import KiwiLean.S0047.FiniteSixRegionAll

/-! Strong induction with an arbitrary number of turns in the source.
The remaining six-row test can be tightened independently. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape

def RouteResidual (k : ℕ) (sixth : Fin 49 → YoungDiagram → Prop) : Prop :=
  ∀ s : Fin 49, k < (stripIndex s).val → Active (stripIndex s) →
    ∀ (a : Tableau ((stripIndex s).val+10) (finiteSource (stripIndex s)))
      {μ : YoungDiagram} (t : Tableau ((stripIndex s).val+10) μ),
    ExteriorRequired μ → 6 ≤ μ.colLen 0 → μ.colLen 0 ≤ (stripIndex s).val+6 →
    (μ.colLen 0 = 6 → sixth s μ) →
    μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s →
    (∀ p : Fin 23, triIndex p = stripIndex s → μ.rowLen 0 < max 2 (μ.rowLen 1)+triGap p) →
    ¬ HasShift (stripIndex s) μ → AvoidsRectangles (stripIndex s) μ →
    ¬ HasRoute (stripIndex s) μ →
    0 < signedMultiplicity a t true ∧ 0 < signedMultiplicity a t false

def SixthTest (k : ℕ) (sixth : Fin 49 → YoungDiagram → Prop) : Prop :=
  ∀ s : Fin 49, k < (stripIndex s).val → Active (stripIndex s) →
    ∀ {μ : YoungDiagram}, Tableau ((stripIndex s).val+10) μ →
    μ.colLen 0 = 6 → μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap s →
    ¬ sixth s μ → Both (finiteSource (stripIndex s)) μ

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem narrow_routed {k : ℕ} (start : 12 ≤ k) {sixth : Fin 49 → YoungDiagram → Prop}
    (sixRows : SixthTest k sixth) (rest : RouteResidual k sixth) (s : Fin 49)
    (above : k < (stripIndex s).val) (active : Active (stripIndex s))
    (prior : Prior (stripIndex s)) : Narrow (stripIndex s) (stripGap s) := by
  apply narrow_of_interior
  intro a μ t req height thin small
  have large : 13 ≤ (stripIndex s).val := by omega
  suffices Both (finiteSource (stripIndex s)) μ from
    ⟨(this true).2 _ _ t,(this false).2 _ _ t⟩
  by_cases three : μ.colLen 0 = 3
  · exact triple_complete s large t three thin
  by_cases four : μ.colLen 0 = 4
  · exact four_boundary s active large t four thin
  by_cases five : μ.colLen 0 = 5
  · exact five_boundary s active large t five thin
  by_cases tall : (stripIndex s).val+7 ≤ μ.colLen 0
  · exact finite_third_tall large t req tall
  by_cases shift : HasShift (stripIndex s) μ
  · exact shifted_of_prior prior t shift
  by_cases path : HasRoute (stripIndex s) μ
  · exact routed_of_prior prior t path
  by_cases left : μ.colLen 0 = 6 → sixth s μ
  · have H := rest s above active a t req (by omega) (by omega) left thin small shift
      (avoids_of_no_shift shift) path
    intro q
    exact Occurs.from_one a t (by cases q <;> first | exact H.1 | exact H.2)
  push Not at left
  exact sixRows s above active t left.1 thin left.2

theorem from_routes {k : ℕ} (start : 12 ≤ k) {sixth : Fin 49 → YoungDiagram → Prop}
    (base : ∀ i : Fin 55, 5 ≤ i.val → i.val ≤ k → Solved i)
    (sixRows : SixthTest k sixth) (rest : RouteResidual k sixth)
    (n : ℕ) (hn : 15 ≤ n) : Goal n := by
  apply from_remaining (by omega : 6 ≤ k) base _ n hn
  intro s hi active a μ t req _ _ _
  have H := solve_prior (by omega : 6 ≤ k) base (narrow_routed start sixRows rest)
    (stripIndex s) (by omega) active a
  exact H.double_required μ t req

def listedSix (s : Fin 49) (μ : YoungDiagram) : Prop :=
  26 ≤ (stripIndex s).val+10 → sixLabel μ ∈ sixExceptions s

theorem listed_test (k : ℕ) : SixthTest k listedSix := by
  intro s _ active μ t height thin miss
  unfold listedSix at miss
  push Not at miss
  exact six_by_inequalities s active miss.1 t height thin miss.2

theorem from_routes_twenty_four (rest : RouteResidual 14 listedSix)
    (n : ℕ) (hn : 15 ≤ n) : Goal n :=
  from_routes (by decide) base24 (listed_test 14) rest n hn

#print axioms narrow_routed
#print axioms from_routes_twenty_four
end
end KiwiLean.S0047.FiniteCore

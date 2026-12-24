import KiwiLean.R549.FiniteCounting
import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# R549 edge-budget companion: the graph ledger and exposure state

Write `a` for the budget parameter, not half the order. The extra local
term consists of the global edge-budget slack, the degree deficiencies
at vertices in the boundary, and the edges inside the boundary. All
three are nonnegative for maximum degree at most `d` and at least
`d*a` edges. No regularity or envelope inequality is assumed here.
-/

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Hypotheses of the nonregular edge-budget companion. -/
structure EdgeBudgetHypotheses (d a : ℕ) : Prop where
  degreePositive : 0 < d
  maxDegreeBound : G.maxDegree ≤ d
  edgeLowerBound : d * a ≤ G.edgeFinset.card

omit [DecidableEq V] in
theorem EdgeBudgetHypotheses.degree_le {d a : ℕ} (h : EdgeBudgetHypotheses G d a) (v : V) :
    G.degree v ≤ d :=
  (G.degree_le_maxDegree v).trans h.maxDegreeBound

omit [Fintype V] in
private lemma incidence_union_left {A B C : Finset V} (disjoint : Disjoint A B) :
    crossCount G (A ∪ B) C = crossCount G A C + crossCount G B C := by
  unfold crossCount
  exact Finset.sum_union disjoint

omit [Fintype V] in
private lemma incidence_union_right {A B C : Finset V} (disjoint : Disjoint B C) :
    crossCount G A (B ∪ C) = crossCount G A B + crossCount G A C := by
  rw [crossCount_comm G A (B ∪ C), incidence_union_left G disjoint, crossCount_comm G B A,
    crossCount_comm G C A]

omit [DecidableEq V] in
private lemma incidence_univ_eq_degreeSum (A : Finset V) :
    crossCount G A univ = ∑ v ∈ A, G.degree v := by
  exact Finset.sum_congr rfl fun v _ => degreeIn_univ G v

omit [Fintype V] in
/-- Induced edges on a disjoint union split into the two internal counts
and one cross count. Each side of the identity is first counted twice
as oriented incidences. -/
theorem internalEdgeCount_union_partition {A B : Finset V} (disjoint : Disjoint A B) :
    internalEdgeCount G (A ∪ B) =
      internalEdgeCount G A + internalEdgeCount G B + crossCount G A B := by
  have oriented :=
    (incidence_union_left G (C := A ∪ B) disjoint).trans
      (congrArg₂ Nat.add (incidence_union_right G (A := A) disjoint)
        (incidence_union_right G (A := B) disjoint))
  rw [crossCount_self G (A ∪ B), crossCount_self G A, crossCount_self G B,
    crossCount_comm G B A] at oriented
  change 2 * internalEdgeCount G (A ∪ B) =
    (2 * internalEdgeCount G A + crossCount G A B) +
      (crossCount G A B + 2 * internalEdgeCount G B) at oriented
  omega

omit [Fintype V] [DecidableEq V] in
theorem internalEdgeCount_zero_of_independent {A : Finset V}
    (independent : G.IsIndepSet (A : Set V)) : internalEdgeCount G A = 0 := by
  apply Nat.eq_zero_of_not_pos
  rw [internalEdgeCount, Finset.card_pos, SimpleGraph.edgeFinset_nonempty,
    SimpleGraph.ne_bot_iff_exists_adj]
  rintro ⟨⟨a, aIn⟩, ⟨b, bIn⟩, edge⟩
  exact (independent_iff_noAdj G).mp independent a aIn b bIn edge

/-- Edges failing to lie in the complement of `A` are incident with
`A`. Counting its degree sum counts its own internal edges twice. -/
theorem edgeCount_add_internal_eq_degreeSum_add_complement (A : Finset V) :
    G.edgeFinset.card + internalEdgeCount G A =
      (∑ v ∈ A, G.degree v) + internalEdgeCount G (univ \ A) := by
  let B := univ \ A
  have disjoint : Disjoint A B := Finset.disjoint_sdiff
  have cover : A ∪ B = univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have degreeA : (∑ v ∈ A, G.degree v) = crossCount G A A + crossCount G A B := by
    rw [← incidence_univ_eq_degreeSum G A, ← incidence_union_right G disjoint, cover]
  have degreeB : (∑ v ∈ B, G.degree v) = crossCount G B A + crossCount G B B := by
    rw [← incidence_univ_eq_degreeSum G B, ← incidence_union_right G disjoint, cover]
  have total : (∑ v ∈ A, G.degree v) + (∑ v ∈ B, G.degree v) = 2 * G.edgeFinset.card := by
    rw [← Finset.sum_union disjoint, cover, SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [degreeB, crossCount_comm G B A, crossCount_self G B] at total
  rw [crossCount_self G A] at degreeA
  change _ = _ + internalEdgeCount G B
  omega

private lemma complement_boundary_eq_union (S : Finset V) (independent : G.IsIndepSet (S : Set V)) :
    univ \ boundary G S = S ∪ residual G S := by
  have noInter := Finset.disjoint_left.mp (boundary_disjoint G S independent)
  ext w
  simp only [residual, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
  exact ⟨fun out => by_cases Or.inl (fun hin => Or.inr ⟨hin, out⟩),
    fun h => h.elim (fun hw => noInter hw) And.right⟩

/-- Exact ordinary edge ledger at an independent exposure: the boundary
degree sum is the number of edges outside the residual graph plus the
extra count of the edges internal to the boundary. -/
theorem exposed_edge_partition (S : Finset V) (independent : G.IsIndepSet (S : Set V)) :
    G.edgeFinset.card + internalEdgeCount G (boundary G S) =
      (∑ v ∈ boundary G S, G.degree v) + internalEdgeCount G (residual G S) := by
  have disjoint : Disjoint S (residual G S) := Finset.disjoint_left.mpr
    (fun _ hv hr => ((mem_residual G).mp hr).1 hv)
  have noCross := (crossCount_comm G S (residual G S)).trans (crossCount_residual_to_exposed G S)
  have residualOnly : internalEdgeCount G (S ∪ residual G S) = internalEdgeCount G (residual G S) := by
    rw [internalEdgeCount_union_partition G disjoint, internalEdgeCount_zero_of_independent G independent,
      noCross, zero_add, add_zero]
  have cover := edgeCount_add_internal_eq_degreeSum_add_complement G (boundary G S)
  rwa [complement_boundary_eq_union G S independent, residualOnly] at cover

omit [DecidableEq V] in
/-- The signed boundary deficiency has a direct sum formula, so the
ledger itself remains exact even without a degree bound. -/
def boundaryDegreeDeficiency (d : ℕ) (S : Finset V) : ℤ :=
  ∑ v ∈ boundary G S, ((d : ℤ) - G.degree v)

/-- The remaining slots `m = n - a - |S|`. -/
def budgetSlots (a : ℕ) (S : Finset V) : ℤ :=
  (Fintype.card V : ℤ) - a - S.card

omit [DecidableEq V] in
/-- The signed surplus `x = a - |N(S)|`. -/
def budgetSurplus (a : ℕ) (S : Finset V) : ℤ :=
  (a : ℤ) - (boundary G S).card

omit [DecidableEq V] in
/-- The exact nonregular surplus \(\eta(S)\) from (C) in EDGE-BUDGET.md. -/
def edgeBudgetExcess (d a : ℕ) (S : Finset V) : ℤ :=
  ((G.edgeFinset.card : ℤ) - (d : ℤ) * a) +
    boundaryDegreeDeficiency G d S + internalEdgeCount G (boundary G S)

omit [DecidableEq V] in
theorem edgeBudgetExcess_nonneg {d a : ℕ} (hypotheses : EdgeBudgetHypotheses G d a) (S : Finset V) :
    0 ≤ edgeBudgetExcess G d a S := by
  have globalSlack : (d : ℤ) * a ≤ G.edgeFinset.card := by exact_mod_cast hypotheses.edgeLowerBound
  have deficiency : 0 ≤ boundaryDegreeDeficiency G d S := by
    apply Finset.sum_nonneg
    intro w _
    have localDegree : (G.degree w : ℤ) ≤ d := by exact_mod_cast hypotheses.degree_le G w
    omega
  unfold edgeBudgetExcess
  omega

/-- Exact displayed identity (C), with no truncation for negative state
coordinate `x` and no regularity or max-degree assumption. -/
theorem edgeBudget_residual_edges_eq (S : Finset V) (d a : ℕ)
    (independent : G.IsIndepSet (S : Set V)) :
    (internalEdgeCount G (residual G S) : ℤ) =
      (d : ℤ) * budgetSurplus G a S + edgeBudgetExcess G d a S := by
  have incidence :
      (G.edgeFinset.card : ℤ) + internalEdgeCount G (boundary G S) =
        (↑(∑ v ∈ boundary G S, G.degree v) : ℤ) + internalEdgeCount G (residual G S) := by
    exact_mod_cast exposed_edge_partition G S independent
  unfold edgeBudgetExcess boundaryDegreeDeficiency budgetSurplus
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  push_cast at incidence
  linear_combination -incidence

/-- The same identity in oriented-degrees form used in the original
coefficientwise envelope proof. -/
theorem budget_residual_degree_identity (S : Finset V) (d a : ℕ)
    (independent : G.IsIndepSet (S : Set V)) :
    (↑(∑ v ∈ residual G S, residualDegree G S v) : ℤ) =
      2 * (d : ℤ) * budgetSurplus G a S + 2 * edgeBudgetExcess G d a S := by
  have oriented :
      (↑(∑ v ∈ residual G S, residualDegree G S v) : ℤ) =
        2 * (internalEdgeCount G (residual G S) : ℤ) := by
    exact_mod_cast crossCount_self G (residual G S)
  rw [oriented, edgeBudget_residual_edges_eq G S d a independent]
  ring

theorem budget_residual_degree_lower (S : Finset V) {d a : ℕ}
    (hypotheses : EdgeBudgetHypotheses G d a) (independent : G.IsIndepSet (S : Set V)) :
    2 * (d : ℤ) * budgetSurplus G a S ≤ (↑(∑ v ∈ residual G S, residualDegree G S v) : ℤ) := by
  rw [budget_residual_degree_identity G S d a independent]
  exact le_add_of_nonneg_right (by positivity [edgeBudgetExcess_nonneg G hypotheses S])

theorem budget_residualDegree_le (S : Finset V) {d a : ℕ}
    (hypotheses : EdgeBudgetHypotheses G d a) (v : V) : residualDegree G S v ≤ d := by
  calc
    residualDegree G S v ≤ degreeIn G univ v := degreeIn_mono G (Finset.subset_univ _) _
    _ = G.degree v := degreeIn_univ G v
    _ ≤ d := hypotheses.degree_le G v

/-- The number of available vertices is precisely `m+x`. -/
theorem budget_residual_card_eq_slots_add_surplus (a : ℕ) (S : Finset V)
    (independent : G.IsIndepSet (S : Set V)) :
    ((residual G S).card : ℤ) = budgetSlots a S + budgetSurplus G a S := by
  have partition : (S.card : ℤ) + (boundary G S).card + (residual G S).card = Fintype.card V := by
    exact_mod_cast card_partition G S independent
  unfold budgetSlots budgetSurplus
  omega

/-- A vertex cover pays for every edge by one of its vertex incidences. -/
theorem edgeCount_le_degreeSum_of_cover (A : Finset V) (cover : G.IsVertexCover (A : Set V)) :
    G.edgeFinset.card ≤ ∑ v ∈ A, G.degree v := by
  have independent : G.IsIndepSet ((univ \ A : Finset V) : Set V) := by
    have complement : ((univ \ A : Finset V) : Set V) = (A : Set V)ᶜ := by ext; simp
    rw [complement]
    exact SimpleGraph.isIndepSet_compl_iff_isVertexCover.mpr cover
  have account := edgeCount_add_internal_eq_degreeSum_add_complement G A
  rw [internalEdgeCount_zero_of_independent G independent, add_zero] at account
  omega

/-- The complement of an independent set is a cover of at least `a`
vertices, including in an irregular graph and for `a=0`. -/
theorem card_independent_add_budget_le (S : Finset V) {d a : ℕ}
    (hypotheses : EdgeBudgetHypotheses G d a) (independent : G.IsIndepSet (S : Set V)) :
    S.card + a ≤ Fintype.card V := by
  have cover : G.IsVertexCover ((univ \ S : Finset V) : Set V) := by
    have complement : ((univ \ S : Finset V) : Set V) = (S : Set V)ᶜ := by ext; simp
    rw [complement]
    exact SimpleGraph.isVertexCover_compl.mpr independent
  have degreeBudget : (∑ v ∈ univ \ S, G.degree v) ≤ d * (univ \ S).card := by
    calc
      (∑ v ∈ univ \ S, G.degree v) ≤ ∑ _v ∈ univ \ S, d :=
        Finset.sum_le_sum (fun v _ => hypotheses.degree_le G v)
      _ = _ := by simp [Nat.mul_comm]
  have size := Nat.le_of_mul_le_mul_left
    (hypotheses.edgeLowerBound.trans ((edgeCount_le_degreeSum_of_cover G _ cover).trans degreeBudget))
    hypotheses.degreePositive
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ] at size
  have contained := Finset.card_le_card (Finset.subset_univ S)
  rw [Finset.card_univ] at contained
  omega

/-- The exposure state lies in the same box used in the regular proof,
with \(M=n-a\) instead of \(n/2\). -/
theorem budget_state_bounds (S : Finset V) {d a : ℕ}
    (hypotheses : EdgeBudgetHypotheses G d a) (independent : G.IsIndepSet (S : Set V)) :
    0 ≤ budgetSlots a S ∧ -budgetSlots a S ≤ budgetSurplus G a S ∧
      budgetSurplus G a S ≤ budgetSlots a S := by
  have support := card_independent_add_budget_le G S hypotheses independent
  have residualCard := budget_residual_card_eq_slots_add_surplus G a S independent
  have orientedUpper : (∑ v ∈ residual G S, residualDegree G S v) ≤
      d * (residual G S).card := by
    calc
      _ ≤ ∑ _v ∈ residual G S, d := Finset.sum_le_sum
        (fun v _ => budget_residualDegree_le G S hypotheses v)
      _ = _ := by simp [Nat.mul_comm]
  have castUpper :
      (↑(∑ v ∈ residual G S, residualDegree G S v) : ℤ) ≤ (d : ℤ) * (residual G S).card := by
    exact_mod_cast orientedUpper
  have orientedLower := budget_residual_degree_lower G S hypotheses independent
  have positive : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hypotheses.degreePositive
  have scaled : (d : ℤ) * (2 * budgetSurplus G a S) ≤ (d : ℤ) * (residual G S).card := by
    convert orientedLower.trans castUpper using 1
    ring
  have twiceX : 2 * budgetSurplus G a S ≤ (residual G S).card :=
    (mul_le_mul_iff_right₀ positive).mp scaled
  have nonneg : 0 ≤ budgetSlots a S := by unfold budgetSlots; omega
  exact ⟨nonneg, by omega, by omega⟩

/-- Exposing one more available vertex uses exactly one slot. -/
theorem budget_slots_insert (a : ℕ) (S : Finset V) {v : V} (hv : v ∉ S) :
    budgetSlots a (insert v S) = budgetSlots a S - 1 := by
  unfold budgetSlots
  rw [Finset.card_insert_of_notMem hv]
  push_cast
  ring

/-- The surplus falls by exactly the chosen vertex's residual degree. -/
theorem budget_surplus_insert (a : ℕ) (S : Finset V)
    (independent : G.IsIndepSet (S : Set V)) {v : V} (hv : v ∈ residual G S) :
    budgetSurplus G a (insert v S) = budgetSurplus G a S - residualDegree G S v := by
  have childIndependent := independent_insert_of_mem_residual G independent hv
  have card : ((residual G (insert v S)).card : ℤ) + 1 + residualDegree G S v =
      (residual G S).card := by exact_mod_cast residual_card_insert_add G S hv
  have parent := budget_residual_card_eq_slots_add_surplus G a S independent
  have child := budget_residual_card_eq_slots_add_surplus G a (insert v S) childIndependent
  rw [budget_slots_insert a S ((mem_residual G).mp hv).1] at child
  omega

/-- Independent extensions beyond the nonregular slot cap are absent. -/
theorem budget_extensionCount_eq_zero_of_slots_lt (S : Finset V) {d a t : ℕ}
    (hypotheses : EdgeBudgetHypotheses G d a) (independent : G.IsIndepSet (S : Set V))
    (large : budgetSlots a S < (t : ℤ)) : extensionCount G S t = 0 := by
  apply Finset.card_eq_zero.mpr
  ext T
  simp only [Finset.notMem_empty, iff_false]
  intro extension
  obtain ⟨available, count, _⟩ := (mem_independentExtensions G).mp extension
  have disjoint : Disjoint S T := Finset.disjoint_left.mpr
    (fun _ hv hvT => ((mem_residual G).mp (available hvT)).1 hv)
  have support := card_independent_add_budget_le G (S ∪ T) hypotheses
    (independent_union_of_extension G independent extension)
  rw [Finset.card_union_of_disjoint disjoint, count] at support
  unfold budgetSlots at large
  omega

#print axioms edgeBudget_residual_edges_eq
#print axioms budget_residual_degree_identity
#print axioms card_independent_add_budget_le
#print axioms budget_state_bounds
#print axioms budget_extensionCount_eq_zero_of_slots_lt

end KiwiLean.R549

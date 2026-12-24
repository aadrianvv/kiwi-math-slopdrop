import KiwiLean.R549.EdgeBudgetCyclicBlock
import KiwiLean.R549.EdgeBudgetRealization
import KiwiLean.R549.EnvelopeAlgebra

/-!
# R549 edge-budget companion: the sharp endpoint lower realization

Write \(a=kd+s\). The actual graph contains \(k-1\) full \(K_{d,d}\)
blocks, one cyclic \(d\)-regular bipartite block of size \(d+s\) on
each side, and \(n-2a\) isolates. In each nontrivial block one may
choose either whole side, and every isolate is available. The
coefficient product counts at least \(2^k\) independent sets of
size \(n-a\). No component-flip upper bound is used here.
-/

set_option autoImplicit false

open scoped BigOperators Polynomial
open Finset Polynomial

namespace KiwiLean.R549

/-- The selected term \(i+j\) in a nonnegative coefficient convolution. -/
private theorem product_term_le_coeff {p q : RatPoly} (pn : CoeffNonneg p) (qn : CoeffNonneg q)
    (i j : ℕ) : p.coeff i * q.coeff j ≤ (p * q).coeff (i + j) := by
  rw [Polynomial.coeff_mul]
  exact Finset.single_le_sum (fun ij _ => mul_nonneg (pn ij.1) (qn ij.2))
    (Finset.mem_antidiagonal.mpr (show (i, j).1 + (i, j).2 = i + j from rfl))

private theorem actual_independence_poly_nonnegative {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    CoeffNonneg (subsetIndependencePoly G univ) := by
  intro t
  rw [coeff_subsetIndependencePoly_univ]
  positivity

private theorem top_block_coefficient_lower {d : ℕ} (dPositive : 0 < d) (j : ℕ) :
    (2 : ℚ) ^ j ≤ (block d ^ j).coeff (j * d) := by
  have blockTop : (block d).coeff d = 2 := by
    rw [block, coeff_sub, coeff_ofNat_mul, coeff_u_pow, Polynomial.coeff_one,
      ite_eq_right (Nat.ne_of_gt dPositive), sub_zero, Nat.choose_self, Nat.cast_one, mul_one]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, pow_succ (block d), pow_succ (2 : ℚ)]
    calc
      (2 : ℚ) ^ j * 2 ≤ (block d ^ j).coeff (j * d) * 2 :=
        mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = (block d ^ j).coeff (j * d) * (block d).coeff d := by rw [blockTop]
      _ ≤ _ := product_term_le_coeff ((block_coeffNonneg d).pow j) (block_coeffNonneg d) (j * d) d

private theorem actual_block_family_polynomial (j d : ℕ) (positive : 0 < d) :
    subsetIndependencePoly (completeBalancedBlockFamily j d) univ = block d ^ j := by
  simpa only [squareBudgetGraph, subsetIndependencePoly_sum_graphs, subsetIndependencePoly_empty_graph,
    Finset.card_univ, Fintype.card_fin, pow_zero, mul_one, one_mul, block, u] using
      squareBudgetGraph_polynomial j d 0 positive

/-- The actual two types of nonisolated endpoint components. -/
abbrev cyclicEndpointCoreGraph (a d : ℕ) :
    SimpleGraph ((Fin (a / d - 1) × (Fin d ⊕ Fin d)) ⊕
      (Fin (d + a % d) ⊕ Fin (d + a % d))) :=
  (completeBalancedBlockFamily (a / d - 1) d).sum (cyclicEndpointBlock (d + a % d) d)

/-- Vertices of the exact endpoint construction: full blocks, a cyclic
block, and the prescribed number of isolated vertices. -/
abbrev cyclicEndpointVertexType (n a d : ℕ) : Type :=
  ((Fin (a / d - 1) × (Fin d ⊕ Fin d)) ⊕
    (Fin (d + a % d) ⊕ Fin (d + a % d))) ⊕ Fin (n - 2 * a)

/-- The graph which realizes the lower bound in the endpoint statement. -/
abbrev cyclicBudgetEndpointGraph (n a d : ℕ) : SimpleGraph (cyclicEndpointVertexType n a d) :=
  (cyclicEndpointCoreGraph a d).sum (⊥ : SimpleGraph (Fin (n - 2 * a)))

private lemma endpoint_near_multiple {a d : ℕ} (dPositive : 0 < d) (aEnough : d ≤ a) :
    (a / d - 1) * d + (d + a % d) = a := by
  have countPositive : 0 < a / d := Nat.div_pos aEnough dPositive
  calc
    (a / d - 1) * d + (d + a % d) = (a / d - 1 + 1) * d + a % d := by ring
    _ = a := by rw [Nat.sub_add_cancel countPositive, Nat.mul_comm, Nat.div_add_mod]

/-- The endpoint graph's actual vertex order is \(n\). -/
theorem cyclicBudgetEndpointGraph_card {n a d : ℕ} (dPositive : 0 < d) (aEnough : d ≤ a)
    (nEnough : 2 * a ≤ n) : Fintype.card (cyclicEndpointVertexType n a d) = n := by
  let j := a / d - 1
  let b := d + a % d
  let q := n - 2 * a
  have split : j * d + b = a := endpoint_near_multiple dPositive aEnough
  calc
    Fintype.card (cyclicEndpointVertexType n a d) = 2 * (j * d + b) + q := by
      simp only [cyclicEndpointVertexType, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        j, b, q]
      ring
    _ = n := by rw [split]; dsimp [q]; omega

/-- The endpoint construction has exactly \(da\) edges. -/
theorem cyclicBudgetEndpointGraph_edges {n a d : ℕ} (dPositive : 0 < d) (aEnough : d ≤ a) :
    (cyclicBudgetEndpointGraph n a d).edgeFinset.card = d * a := by
  let j := a / d - 1
  let b := d + a % d
  let q := n - 2 * a
  let _ : NeZero b := ⟨by dsimp [b]; omega⟩
  have enough : d ≤ b := by dsimp [b]; omega
  have split : j * d + b = a := endpoint_near_multiple dPositive aEnough
  have cycles : (cyclicEndpointBlock b d).edgeFinset.card = b * d := cyclicEndpointBlock_edge_count enough
  have emptyEdges (F : Fintype ((⊥ : SimpleGraph (Fin q)).edgeSet)) :
      (@SimpleGraph.edgeFinset (Fin q) ⊥ F).card = 0 :=
    Finset.card_eq_zero.mpr ((@SimpleGraph.edgeFinset_eq_empty (Fin q) ⊥ F).mpr rfl)
  unfold cyclicBudgetEndpointGraph cyclicEndpointCoreGraph
  rw [edgeCount_sum_graphs, edgeCount_sum_graphs, completeBalancedBlockFamily_edge_count]
  change j * d ^ 2 + (cyclicEndpointBlock b d).edgeFinset.card + _ = d * a
  rw [cycles, emptyEdges _, add_zero, ← split]
  ring

private lemma degree_neighborhood_fintype_irrel {V : Type*} (G : SimpleGraph V) (v : V)
    (I J : Fintype (G.neighborSet v)) : @SimpleGraph.degree V G v I = @SimpleGraph.degree V G v J :=
  congrArg (fun F => @SimpleGraph.degree V G v F) (Subsingleton.elim I J)

/-- Every nonisolated endpoint-construction vertex has degree \(d\);
the remaining summand is edgeless. -/
theorem cyclicBudgetEndpointGraph_supported_degrees {n a d : ℕ} (dPositive : 0 < d) :
    (∀ v : (Fin (a / d - 1) × (Fin d ⊕ Fin d)) ⊕ (Fin (d + a % d) ⊕ Fin (d + a % d)),
        (cyclicBudgetEndpointGraph n a d).degree (Sum.inl v) = d) ∧
      (∀ w : Fin (n - 2 * a), (cyclicBudgetEndpointGraph n a d).degree (Sum.inr w) = 0) := by
  let j := a / d - 1
  let b := d + a % d
  let q := n - 2 * a
  let G := completeBalancedBlockFamily j d
  let C := cyclicEndpointBlock b d
  let F := G.sum C
  let I : SimpleGraph (Fin q) := ⊥
  let _ : NeZero b := ⟨by dsimp [b]; omega⟩
  have enough : d ≤ b := by dsimp [b]; omega
  have inner (v : (Fin j × (Fin d ⊕ Fin d)) ⊕ (Fin b ⊕ Fin b)) : F.degree v = d := by
    rcases v with v | w
    · have h := (degree_sum_graph_inl G C v).trans ((completeBalancedBlockFamily_regular j d).degree_eq v)
      exact (degree_neighborhood_fintype_irrel F (Sum.inl v) _ _).trans h
    · have h := (degree_sum_graph_inr G C w).trans ((cyclicEndpointBlock_regular enough).degree_eq w)
      exact (degree_neighborhood_fintype_irrel F (Sum.inr w) _ _).trans h
  constructor
  · intro v
    have h := (degree_sum_graph_inl F I v).trans
      ((degree_neighborhood_fintype_irrel F v _ _).trans (inner v))
    exact (degree_neighborhood_fintype_irrel (F.sum I) (Sum.inl v) _ _).trans h
  · intro w
    have h := (degree_sum_graph_inr F I w).trans (SimpleGraph.bot_degree w)
    exact (degree_neighborhood_fintype_irrel (F.sum I) (Sum.inr w) _ _).trans h

/-- Thus the actual graph meets the maximum-degree and edge-budget
hypotheses of the arbitrary-budget endpoint theorem. -/
theorem cyclicBudgetEndpointGraph_satisfies_budget {n a d : ℕ} (dPositive : 0 < d) (aEnough : d ≤ a) :
    EdgeBudgetHypotheses (cyclicBudgetEndpointGraph n a d) d a := by
  refine ⟨dPositive, ?_, by rw [cyclicBudgetEndpointGraph_edges dPositive aEnough]⟩
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  obtain ⟨supported, isolated⟩ := cyclicBudgetEndpointGraph_supported_degrees (n := n) (a := a) dPositive
  rintro (v | w)
  · exact ((degree_neighborhood_fintype_irrel (cyclicBudgetEndpointGraph n a d) (Sum.inl v) _ _).trans
      (supported v)).le
  · exact ((degree_neighborhood_fintype_irrel (cyclicBudgetEndpointGraph n a d) (Sum.inr w) _ _).trans
      (isolated w)).le.trans (Nat.zero_le _)

/-- Lower half of the sharp endpoint statement, exhibited by the
actual cyclic construction. The matching upper half is independent. -/
theorem cyclicBudgetEndpointGraph_independentSets_lower {n a d : ℕ}
    (dPositive : 0 < d) (aEnough : d ≤ a) (nEnough : 2 * a ≤ n) :
    2 ^ (a / d) ≤ independentSetCount (cyclicBudgetEndpointGraph n a d) (n - a) := by
  let k := a / d
  let j := k - 1
  let b := d + a % d
  let q := n - 2 * a
  let P := block d ^ j
  let C := subsetIndependencePoly (cyclicEndpointBlock b d) univ
  let U := u ^ q
  have kPositive : 0 < k := Nat.div_pos aEnough dPositive
  have kSucc : j + 1 = k := Nat.sub_add_cancel kPositive
  have bPositive : 0 < b := by dsimp [b]; omega
  have split : j * d + b = a := endpoint_near_multiple dPositive aEnough
  have endpoint : j * d + b + q = n - a := by dsimp [q]; omega
  have topFull : (2 : ℚ) ^ j ≤ P.coeff (j * d) := top_block_coefficient_lower dPositive j
  have topCyclic : (2 : ℚ) ≤ C.coeff b := by
    change 2 ≤ (subsetIndependencePoly (cyclicEndpointBlock b d) univ).coeff b
    rw [coeff_subsetIndependencePoly_univ]
    exact_mod_cast cyclicEndpointBlock_independentSets_lower (d := d) bPositive
  have topIsolates : U.coeff q = 1 := by
    change (u ^ q).coeff q = 1
    rw [coeff_u_pow, Nat.choose_self, Nat.cast_one]
  have pNonneg : CoeffNonneg P := (block_coeffNonneg d).pow j
  have cNonneg : CoeffNonneg C := actual_independence_poly_nonnegative (cyclicEndpointBlock b d)
  have uNonneg : CoeffNonneg U := u_coeffNonneg.pow q
  have available : (2 : ℚ) ^ k ≤ (P * C * U).coeff (n - a) := by
    rw [← endpoint, ← kSucc, pow_succ]
    calc
      (2 : ℚ) ^ j * 2 ≤ P.coeff (j * d) * C.coeff b :=
        mul_le_mul topFull topCyclic (by norm_num) (pNonneg _)
      _ ≤ (P * C).coeff (j * d + b) := product_term_le_coeff pNonneg cNonneg _ _
      _ = (P * C).coeff (j * d + b) * U.coeff q := by rw [topIsolates, mul_one]
      _ ≤ _ := product_term_le_coeff (pNonneg.mul cNonneg) uNonneg _ _
  have actual : subsetIndependencePoly (cyclicBudgetEndpointGraph n a d) univ = P * C * U := by
    unfold cyclicBudgetEndpointGraph cyclicEndpointCoreGraph
    rw [subsetIndependencePoly_sum_graphs, subsetIndependencePoly_sum_graphs,
      actual_block_family_polynomial _ _ dPositive, subsetIndependencePoly_empty_graph,
      Finset.card_univ, Fintype.card_fin]
    rfl
  rw [← actual, coeff_subsetIndependencePoly_univ] at available
  exact_mod_cast available

/-- The exact endpoint construction with all hypotheses and the attained
lower count, on an actual finite graph of order \(n\). -/
theorem cyclicBudgetEndpointGraph_lower_realization {n a d : ℕ}
    (dPositive : 0 < d) (aEnough : d ≤ a) (nEnough : 2 * a ≤ n) :
    Fintype.card (cyclicEndpointVertexType n a d) = n ∧
      (cyclicBudgetEndpointGraph n a d).edgeFinset.card = d * a ∧
      EdgeBudgetHypotheses (cyclicBudgetEndpointGraph n a d) d a ∧
      2 ^ (a / d) ≤ independentSetCount (cyclicBudgetEndpointGraph n a d) (n - a) :=
  ⟨cyclicBudgetEndpointGraph_card dPositive aEnough nEnough,
    cyclicBudgetEndpointGraph_edges dPositive aEnough,
    cyclicBudgetEndpointGraph_satisfies_budget dPositive aEnough,
    cyclicBudgetEndpointGraph_independentSets_lower dPositive aEnough nEnough⟩

#print axioms cyclicBudgetEndpointGraph_supported_degrees
#print axioms cyclicBudgetEndpointGraph_lower_realization

end KiwiLean.R549

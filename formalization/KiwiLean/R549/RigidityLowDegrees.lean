import KiwiLean.R549.RigidityAttainment
import KiwiLean.R549.RigidityBoundary
import Mathlib.Tactic.Linarith

/-!
# R549: exact low-degree equality

Two markings give the number of ordered pairs in the residual graph.
At the next root coefficient, the regular-degree ledger makes every
singleton term independent of the graph except the edges in its open
neighborhood. Thus the cubic coefficient agrees with the balanced-block
reference exactly when there are no triangles.
-/

set_option autoImplicit false

open scoped BigOperators Polynomial
open Finset Polynomial

namespace KiwiLean.R549

section ActualCounts

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma lowDegree_singletonIndependent (v : V) :
    G.IsIndepSet (({v} : Finset V) : Set V) := by
  apply (independent_iff_noAdj G).mpr
  intro a ha b hb
  simp only [Finset.mem_singleton] at ha hb
  subst a b
  exact G.irrefl

omit [DecidableEq V] in
private lemma lowDegree_boundary_card_singleton {d : ℕ} (regular : G.IsRegularOfDegree d) (v : V) :
    (boundary G {v}).card = d := by
  have same : boundary G {v} = G.neighborFinset v := by
    ext a
    simp [mem_boundary, G.mem_neighborFinset]
  rw [same, G.card_neighborFinset_eq_degree, regular.degree_eq]

private lemma residual_card_singleton_of_regular {d : ℕ} (regular : G.IsRegularOfDegree d) (v : V) :
    (residual G {v}).card = Fintype.card V - d - 1 := by
  have cards := card_partition G {v} (lowDegree_singletonIndependent G v)
  rw [Finset.card_singleton, lowDegree_boundary_card_singleton G regular v] at cards
  omega

private lemma marked_root_coeff (k : ℕ) :
    (k + 1) * independentSetCount G (k + 1) = ∑ w : V, extensionCount G {w} k := by
  simpa [independentSetCount] using marked_extension_count G ∅ k

@[simp] theorem independentSetCount_zero : independentSetCount G 0 = 1 :=
  extensionCount_zero G ∅

@[simp] theorem independentSetCount_one : independentSetCount G 1 = Fintype.card V := by
  simp [independentSetCount]

/-- Every first vertex has exactly `n-d-1` independent second choices. -/
theorem twice_independentSetCount_two {d : ℕ} (regular : G.IsRegularOfDegree d) :
    2 * independentSetCount G 2 = Fintype.card V * (Fintype.card V - d - 1) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, marked_root_coeff]
  simp [residual_card_singleton_of_regular G regular]

private lemma residual_two_count (S : Finset V) :
    2 * extensionCount G S 2 +
      (∑ w ∈ residual G S, residualDegree G S w) + (residual G S).card =
      (residual G S).card * (residual G S).card := by
  have mark : 2 * extensionCount G S 2 =
      ∑ w ∈ residual G S, (residual G (insert w S)).card := by
    simpa only [extensionCount_one] using marked_extension_count G S 1
  rw [mark]
  calc
    (∑ w ∈ residual G S, (residual G (insert w S)).card) +
        (∑ w ∈ residual G S, residualDegree G S w) + (residual G S).card =
      ∑ w ∈ residual G S, ((residual G (insert w S)).card + residualDegree G S w + 1) := by
        simp [Finset.sum_add_distrib]
    _ = _ := by
      have each (w : V) (hw : w ∈ residual G S) :
          (residual G (insert w S)).card + residualDegree G S w + 1 = (residual G S).card := by
        have := residual_card_insert_add G S hw
        omega
      exact Finset.sum_const_nat each

/-- Summing these edges over singleton neighborhoods counts every triangle
three times. Only positivity, not a division by three, is needed below. -/
def singletonBoundaryEdgeSum : ℕ :=
  ∑ v : V, internalEdgeCount G (boundary G {v})

omit [DecidableEq V] in
theorem singletonBoundaryEdgeSum_pos_iff :
    0 < singletonBoundaryEdgeSum G ↔ TriangleWitness G := by
  rw [triangleWitness_iff_boundary_singleton_edge]
  classical
  simpa only [singletonBoundaryEdgeSum, Finset.mem_univ, true_and] using
    (Finset.sum_pos_iff_of_nonneg
      (s := (univ : Finset V)) (f := fun v => internalEdgeCount G (boundary G {v}))
      (fun _ _ => Nat.zero_le _))

/-- The cubic count is an expression in `n,d` less exactly twice the
singleton edge sum, after multiplying the count by six. This form follows
from the marked identity and regular-degree ledger without an additional
inclusion-exclusion construction for triangles. -/
theorem six_independentSetCount_three {d : ℕ} (regular : G.IsRegularOfDegree d) :
    let n := Fintype.card V
    let r : ℤ := (↑(n - d - 1) : ℤ)
    6 * (independentSetCount G 3 : ℤ) + 2 * (singletonBoundaryEdgeSum G : ℤ) =
      (n : ℤ) * (r * r - r - (d : ℤ) * ((n : ℤ) - 2 * d)) := by
  let n := Fintype.card V
  let r : ℤ := (↑(n - d - 1) : ℤ)
  let common : ℤ := r * r - r - (d : ℤ) * ((n : ℤ) - 2 * d)
  change 6 * (independentSetCount G 3 : ℤ) + 2 * (singletonBoundaryEdgeSum G : ℤ) =
    (n : ℤ) * common
  have singleton (v : V) :
      2 * (extensionCount G {v} 2 : ℤ) + 2 * (internalEdgeCount G (boundary G {v}) : ℤ) = common := by
    have pairAfterOne : 2 * (extensionCount G {v} 2 : ℤ) +
        (↑(∑ w ∈ residual G {v}, residualDegree G {v} w) : ℤ) +
        ((residual G {v}).card : ℤ) =
        ((residual G {v}).card : ℤ) * ((residual G {v}).card : ℤ) := by
      exact_mod_cast residual_two_count G {v}
    rw [residual_card_singleton_of_regular G regular v] at pairAfterOne
    have ledger := residual_degree_ledger G {v} regular (lowDegree_singletonIndependent G v)
    rw [lowDegree_boundary_card_singleton G regular v] at ledger
    change 2 * (extensionCount G {v} 2 : ℤ) +
      (↑(∑ w ∈ residual G {v}, residualDegree G {v} w) : ℤ) + r = r * r at pairAfterOne
    rw [ledger] at pairAfterOne
    dsimp [common, n] at *
    linarith only [pairAfterOne]
  have marked : 3 * (independentSetCount G 3 : ℤ) = ∑ v : V, (extensionCount G {v} 2 : ℤ) := by
    exact_mod_cast marked_root_coeff G 2
  have all := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => singleton v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← marked] at all
  have castEdges :
      (singletonBoundaryEdgeSum G : ℤ) = ∑ v : V, (internalEdgeCount G (boundary G {v}) : ℤ) := by
    unfold singletonBoundaryEdgeSum
    push_cast
    rfl
  rw [← castEdges, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  linarith only [all]

end ActualCounts

section ReferenceGraph

private def blockModel (j d : ℕ) : SimpleGraph (Fin j × (Fin d ⊕ Fin d)) where
  Adj a b := a.1 = b.1 ∧ (completeBipartiteGraph (Fin d) (Fin d)).Adj a.2 b.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => (completeBipartiteGraph (Fin d) (Fin d)).irrefl h.2⟩

private instance blockModelDecidableAdj (j d : ℕ) : DecidableRel (blockModel j d).Adj :=
  fun a b => by
    change Decidable (a.1 = b.1 ∧ (completeBipartiteGraph (Fin d) (Fin d)).Adj a.2 b.2)
    unfold completeBipartiteGraph
    infer_instance

private def modelLeft {j d : ℕ} (i : Fin j) : Finset (Fin j × (Fin d ⊕ Fin d)) :=
  (univ : Finset (Fin d)).map ⟨fun x => (i, Sum.inl x), fun _ _ h =>
    Sum.inl_injective (congrArg Prod.snd h)⟩

private def modelRight {j d : ℕ} (i : Fin j) : Finset (Fin j × (Fin d ⊕ Fin d)) :=
  (univ : Finset (Fin d)).map ⟨fun x => (i, Sum.inr x), fun _ _ h =>
    Sum.inr_injective (congrArg Prod.snd h)⟩

@[simp] private lemma mem_modelLeft {j d : ℕ} {i : Fin j} {a : Fin j × (Fin d ⊕ Fin d)} :
    a ∈ (modelLeft i : Finset (Fin j × (Fin d ⊕ Fin d))) ↔ a.1 = i ∧ a.2.isLeft := by
  obtain ⟨a, x⟩ := a
  rw [modelLeft, Finset.mem_map]
  change (∃ y : Fin d, y ∈ univ ∧ (i, Sum.inl y) = (a, x)) ↔ a = i ∧ x.isLeft
  cases x <;> simp [eq_comm]

@[simp] private lemma mem_modelRight {j d : ℕ} {i : Fin j} {a : Fin j × (Fin d ⊕ Fin d)} :
    a ∈ (modelRight i : Finset (Fin j × (Fin d ⊕ Fin d))) ↔ a.1 = i ∧ a.2.isRight := by
  obtain ⟨a, x⟩ := a
  rw [modelRight, Finset.mem_map]
  change (∃ y : Fin d, y ∈ univ ∧ (i, Sum.inr y) = (a, x)) ↔ a = i ∧ x.isRight
  cases x <;> simp [eq_comm]

private lemma modelComponent {j d : ℕ} (i : Fin j) :
    BipartiteBlock (blockModel j d) d (modelLeft i) (modelRight i) where
  disjoint := by
    apply Finset.disjoint_left.mpr
    rintro ⟨a, x | x⟩ <;> simp
  leftCard := by simp [modelLeft]
  rightCard := by simp [modelRight]
  leftNeighbors := by
    rintro ⟨a, x | x⟩ ha
    · have h : a = i := by simpa using ha
      subst a
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      cases w with
      | mk wi ws => cases ws <;> simp [blockModel, completeBipartiteGraph_adj, @eq_comm (Fin j) i wi]
    · simp at ha
  rightNeighbors := by
    rintro ⟨a, x | x⟩ ha
    · simp at ha
    · have h : a = i := by simpa using ha
      subst a
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      cases w with
      | mk wi ws => cases ws <;> simp [blockModel, completeBipartiteGraph_adj, @eq_comm (Fin j) i wi]

private lemma blockModel_balanced (j d : ℕ) : BalancedBipartiteBlocks (blockModel j d) d := by
  rintro ⟨i, x | x⟩
  · exact ⟨modelLeft i, modelRight i, by simp, modelComponent i⟩
  · let block : BipartiteBlock (blockModel j d) d (modelLeft i) (modelRight i) := modelComponent i
    exact ⟨modelRight i, modelLeft i, by simp,
      ⟨block.disjoint.symm, block.rightCard, block.leftCard, block.rightNeighbors, block.leftNeighbors⟩⟩

private lemma blockModel_regular (j d : ℕ) : (blockModel j d).IsRegularOfDegree d := by
  intro v
  obtain ⟨L, R, vL, B⟩ := blockModel_balanced j d v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, B.leftNeighbors v vL, B.rightCard]

private lemma blockModel_triangleFree (j d : ℕ) (dPositive : 0 < d) : ¬ TriangleWitness (blockModel j d) :=
  (balancedBlocks_iff_noWitnesses (G := blockModel j d) dPositive
    (blockModel_regular j d)).mp (blockModel_balanced j d) |>.1


/-- The canonical graph of exactly `k` disjoint copies of `K_{d,d}`.
This publicly reuses the same model as the low-degree comparison. -/
abbrev completeBalancedBlockFamily (k d : ℕ) : SimpleGraph (Fin k × (Fin d ⊕ Fin d)) :=
  blockModel k d

instance completeBalancedBlockFamilyDecidableAdj (k d : ℕ) :
    DecidableRel (completeBalancedBlockFamily k d).Adj :=
  blockModelDecidableAdj k d

theorem completeBalancedBlockFamily_balanced (k d : ℕ) :
    BalancedBipartiteBlocks (completeBalancedBlockFamily k d) d :=
  blockModel_balanced k d

theorem completeBalancedBlockFamily_regular (k d : ℕ) :
    (completeBalancedBlockFamily k d).IsRegularOfDegree d :=
  blockModel_regular k d

end ReferenceGraph

section Comparison

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma compare_reference_lowDegree {d M : ℕ} (dPositive : 0 < d) (divisible : d ∣ M)
    (regular : G.IsRegularOfDegree d) (order : Fintype.card V = 2 * M) :
    (∀ t, t ≤ 2 →
      (independentSetCount G t : ℚ) =
      (((2 : ℚ[X]) * (1 + X) ^ d - 1) ^ (Fintype.card V / (2 * d))).coeff t) ∧
    ((independentSetCount G 3 : ℚ) =
      (((2 : ℚ[X]) * (1 + X) ^ d - 1) ^ (Fintype.card V / (2 * d))).coeff 3 ↔ ¬ TriangleWitness G) := by
  obtain ⟨j, indexed⟩ := divisible
  let model := blockModel j d
  have modelOrder : Fintype.card (Fin j × (Fin d ⊕ Fin d)) = 2 * M := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, indexed, two_mul]
    ring
  have modelCard : Fintype.card (Fin j × (Fin d ⊕ Fin d)) = Fintype.card V := modelOrder.trans order.symm
  have coefficient (t : ℕ) :
      (independentSetCount model t : ℚ) =
        (((2 : ℚ[X]) * (1 + X) ^ d - 1) ^ (Fintype.card V / (2 * d))).coeff t := by
    rw [← modelCard]
    exact independentSetCount_eq_reference_of_balancedBlocks model dPositive ⟨j, indexed⟩
      modelOrder (blockModel_balanced j d) t
  refine ⟨?_, ?_⟩
  · intro t h
    rw [← coefficient]
    have threeCases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases threeCases with rfl | rfl | rfl
    · simp
    · simp [modelCard]
    · have orig := twice_independentSetCount_two G regular
      have ref := twice_independentSetCount_two model (blockModel_regular j d)
      rw [modelCard] at ref
      exact_mod_cast (show independentSetCount G 2 = independentSetCount model 2 by omega)
  · rw [← coefficient]
    have orig := six_independentSetCount_three G regular
    have ref := six_independentSetCount_three model (blockModel_regular j d)
    dsimp only at orig ref
    rw [modelCard] at ref
    have noModelTriangle : ¬ TriangleWitness model := blockModel_triangleFree j d dPositive
    have refZero : singletonBoundaryEdgeSum model = 0 := by
      have noPositive : ¬ 0 < singletonBoundaryEdgeSum model :=
        fun h => noModelTriangle ((singletonBoundaryEdgeSum_pos_iff model).mp h)
      omega
    have difference : 6 * (independentSetCount G 3 : ℤ) + 2 * (singletonBoundaryEdgeSum G : ℤ) =
        6 * (independentSetCount model 3 : ℤ) := by
      rw [refZero, Nat.cast_zero, mul_zero, add_zero] at ref
      exact orig.trans ref.symm
    constructor
    · intro same triangle
      have sameInt : (independentSetCount G 3 : ℤ) = (independentSetCount model 3 : ℤ) := by
        exact_mod_cast same
      have positive := (singletonBoundaryEdgeSum_pos_iff G).mpr triangle
      omega
    · intro noTriangle
      have noPositive : ¬ 0 < singletonBoundaryEdgeSum G :=
        fun h => noTriangle ((singletonBoundaryEdgeSum_pos_iff G).mp h)
      have sameInt : (independentSetCount G 3 : ℤ) = (independentSetCount model 3 : ℤ) := by omega
      exact_mod_cast sameInt

/-- Every admissible regular graph agrees with the reference in degrees 0, 1, 2. -/
theorem independentSetCount_lowDegrees_eq_reference {d M : ℕ} (dPositive : 0 < d) (divisible : d ∣ M)
    (regular : G.IsRegularOfDegree d) (order : Fintype.card V = 2 * M)
    {t : ℕ} (small : t ≤ 2) :
    (independentSetCount G t : ℚ) =
      (((2 : ℚ[X]) * (1 + X) ^ d - 1) ^ (Fintype.card V / (2 * d))).coeff t :=
  (compare_reference_lowDegree G dPositive divisible regular order).1 t small

/-- At degree 3, equality is exactly triangle-freeness. -/
theorem independentSetCount_three_eq_reference_iff_noTriangle {d M : ℕ} (dPositive : 0 < d)
    (divisible : d ∣ M) (regular : G.IsRegularOfDegree d) (order : Fintype.card V = 2 * M) :
    (independentSetCount G 3 : ℚ) =
      (((2 : ℚ[X]) * (1 + X) ^ d - 1) ^ (Fintype.card V / (2 * d))).coeff 3 ↔ ¬ TriangleWitness G :=
  (compare_reference_lowDegree G dPositive divisible regular order).2

end Comparison

#print axioms six_independentSetCount_three
#print axioms independentSetCount_lowDegrees_eq_reference
#print axioms independentSetCount_three_eq_reference_iff_noTriangle

end KiwiLean.R549

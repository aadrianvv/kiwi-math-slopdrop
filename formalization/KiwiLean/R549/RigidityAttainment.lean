import KiwiLean.R549.FiniteCounting
import KiwiLean.R549.Rigidity
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Polynomial.Coeff

/-!
# R549: actual polynomial attainment on balanced bipartite components

The independent subsets of a disjoint union split uniquely into their
parts on the two sides. Within one complete bipartite component, an
independent set lies in one side, with the empty set counted twice.
Peeling closed components proves attainment at every coefficient.
-/

set_option autoImplicit false

open scoped BigOperators Polynomial
open Finset Polynomial

namespace KiwiLean.R549

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
private def eligibleSubsets (A : Finset V) : Finset (Finset V) :=
  A.powerset.filter fun T => G.IsIndepSet (T : Set V)

omit [Fintype V] in
private lemma mem_eligibleSubsets {A T : Finset V} :
    T ∈ eligibleSubsets G A ↔ T ⊆ A ∧ G.IsIndepSet (T : Set V) := by
  simp [eligibleSubsets]

omit [Fintype V] in
/-- The generating polynomial for all independent sets contained in `A`. -/
noncomputable def subsetIndependencePoly (A : Finset V) : ℚ[X] :=
  ∑ T ∈ eligibleSubsets G A, X ^ T.card

/-- The coefficient of the entire actual independence polynomial is the
finite count used by the residual-state argument. -/
theorem coeff_subsetIndependencePoly_univ (t : ℕ) :
    (subsetIndependencePoly G univ).coeff t = (independentSetCount G t : ℚ) := by
  have fixedSize :
      (eligibleSubsets G univ).filter (fun T => t = T.card) = independentExtensions G ∅ t := by
    ext T
    simp [mem_eligibleSubsets, mem_independentExtensions, eq_comm, and_comm]
  unfold subsetIndependencePoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [← Finset.sum_filter (fun T : Finset V => t = T.card) (fun _ => (1 : ℚ)), fixedSize]
  simp [independentSetCount, extensionCount]

omit [Fintype V] in
private lemma subsetIndependencePoly_empty :
    subsetIndependencePoly G ∅ = 1 := by
  have onlyEmpty : eligibleSubsets G ∅ = {∅} := by
    ext T
    simp only [mem_eligibleSubsets, Finset.mem_singleton, Finset.subset_empty]
    refine ⟨And.left, ?_⟩
    rintro rfl
    simp [SimpleGraph.isIndepSet_iff]
  rw [subsetIndependencePoly, onlyEmpty, Finset.sum_singleton, Finset.card_empty, pow_zero]

omit [Fintype V] [DecidableRel G.Adj] in
private lemma across_noAdj_union_isIndep {A B P Q : Finset V} (pA : P ⊆ A) (qB : Q ⊆ B)
    (noCross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (Pind : G.IsIndepSet (P : Set V)) (Qind : G.IsIndepSet (Q : Set V)) :
    G.IsIndepSet ((P ∪ Q : Finset V) : Set V) := by
  apply (independent_iff_noAdj G).mpr
  intro u hu v hv edge
  rcases Finset.mem_union.mp hu with huP | huQ <;> rcases Finset.mem_union.mp hv with hvP | hvQ
  · exact (independent_iff_noAdj G).mp Pind u huP v hvP edge
  · exact noCross u (pA huP) v (qB hvQ) edge
  · exact noCross v (pA hvP) u (qB huQ) edge.symm
  · exact (independent_iff_noAdj G).mp Qind u huQ v hvQ edge

omit [Fintype V] in
/-- The ordinary product rule, by intersection with the two vertex parts. -/
theorem subsetIndependencePoly_union {A B : Finset V} (disjoint : Disjoint A B)
    (noCross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    subsetIndependencePoly G (A ∪ B) = subsetIndependencePoly G A * subsetIndependencePoly G B := by
  unfold subsetIndependencePoly
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_product']
  let split (T : Finset V) : Finset V × Finset V := (T ∩ A, T ∩ B)
  let join (PQ : Finset V × Finset V) := PQ.1 ∪ PQ.2
  refine Finset.sum_nbij' split join ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have ind := ((mem_eligibleSubsets G).mp hT).2
    exact Finset.mem_product.mpr ⟨(mem_eligibleSubsets G).mpr
      ⟨Finset.inter_subset_right, ind.mono Finset.inter_subset_left⟩,
      (mem_eligibleSubsets G).mpr ⟨Finset.inter_subset_right, ind.mono Finset.inter_subset_left⟩⟩
  · intro PQ hpq
    have p := (mem_eligibleSubsets G).mp (Finset.mem_product.mp hpq).1
    have q := (mem_eligibleSubsets G).mp (Finset.mem_product.mp hpq).2
    exact (mem_eligibleSubsets G).mpr ⟨Finset.union_subset_union p.1 q.1,
      across_noAdj_union_isIndep G p.1 q.1 noCross p.2 q.2⟩
  · intro T hT
    change (T ∩ A) ∪ (T ∩ B) = T
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr ((mem_eligibleSubsets G).mp hT).1]
  · intro PQ hpq
    have p := ((mem_eligibleSubsets G).mp (Finset.mem_product.mp hpq).1).1
    have q := ((mem_eligibleSubsets G).mp (Finset.mem_product.mp hpq).2).1
    have pB : PQ.1 ∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (disjoint.mono_left p)
    have qA : PQ.2 ∩ A = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (disjoint.symm.mono_left q)
    exact Prod.ext (by
      change (PQ.1 ∪ PQ.2) ∩ A = PQ.1
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr p, qA, Finset.union_empty]) (by
      change (PQ.1 ∪ PQ.2) ∩ B = PQ.2
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr q, pB, Finset.empty_union])
  · intro T hT
    have p : T ∩ A ⊆ A := Finset.inter_subset_right
    have q : T ∩ B ⊆ B := Finset.inter_subset_right
    have disjointParts : Disjoint (T ∩ A) (T ∩ B) := disjoint.mono p q
    have cardSplit : (T ∩ A).card + (T ∩ B).card = T.card := by
      rw [← Finset.card_union_of_disjoint disjointParts, ← Finset.inter_union_distrib_left,
        Finset.inter_eq_left.mpr ((mem_eligibleSubsets G).mp hT).1]
    change (X : ℚ[X]) ^ T.card = X ^ (T ∩ A).card * X ^ (T ∩ B).card
    rw [← pow_add, cardSplit]

omit [Fintype V] in
private lemma sum_powerset_X_pow (A : Finset V) :
    (∑ T ∈ A.powerset, (X : ℚ[X]) ^ T.card) = (1 + X) ^ A.card := by
  simpa only [Finset.prod_const, one_pow, mul_one, add_comm X 1] using
    (Finset.prod_add (fun _ : V => (X : ℚ[X])) (fun _ => 1) A).symm

private lemma closedBlock_noCross {d : ℕ} {L R : Finset V} (block : BipartiteBlock G d L R)
    {a b : V} (inside : a ∈ L ∪ R) (adjacent : G.Adj a b) : b ∈ L ∪ R := by
  rcases Finset.mem_union.mp inside with inL | inR
  · exact Finset.mem_union_right L ((block.adj_iff_mem_right inL).mp adjacent)
  · exact Finset.mem_union_left R ((block.adj_iff_mem_left inR).mp adjacent)

private lemma completeBlock_eligible {d : ℕ} {L R : Finset V} (block : BipartiteBlock G d L R) :
    eligibleSubsets G (L ∪ R) = L.powerset ∪ R.powerset := by
  ext T
  simp only [mem_eligibleSubsets, Finset.mem_union, Finset.mem_powerset]
  constructor
  · rintro ⟨whereT, independent⟩
    by_cases hitsLeft : ∃ v ∈ T, v ∈ L
    · obtain ⟨a, aT, aL⟩ := hitsLeft
      left
      intro b bT
      rcases Finset.mem_union.mp (whereT bT) with bL | bR
      · exact bL
      · exact ((independent_iff_noAdj G).mp independent a aT b bT
          ((block.adj_iff_mem_right aL).mpr bR)).elim
    · right
      intro b bT
      rcases Finset.mem_union.mp (whereT bT) with bL | bR
      · exact (hitsLeft ⟨b, bT, bL⟩).elim
      · exact bR
  · rintro (inL | inR)
    · refine ⟨fun _ h => Finset.mem_union_left _ (inL h), (independent_iff_noAdj G).mpr ?_⟩
      intro a aT b bT edge
      exact (Finset.disjoint_left.mp block.disjoint) (inL bT)
        ((block.adj_iff_mem_right (inL aT)).mp edge)
    · refine ⟨fun _ h => Finset.mem_union_right _ (inR h), (independent_iff_noAdj G).mpr ?_⟩
      intro a aT b bT edge
      exact (Finset.disjoint_left.mp block.disjoint) ((block.adj_iff_mem_left (inR aT)).mp edge) (inR bT)

private lemma completeBlock_poly {d : ℕ} {L R : Finset V} (block : BipartiteBlock G d L R) :
    subsetIndependencePoly G (L ∪ R) = (2 : ℚ[X]) * (1 + X) ^ d - 1 := by
  have onlyEmpty : L.powerset ∩ R.powerset = {∅} := by
    ext T
    simp only [Finset.mem_inter, Finset.mem_powerset, Finset.mem_singleton]
    exact ⟨fun h => Finset.eq_empty_iff_forall_notMem.mpr
      fun _ hw => (Finset.disjoint_left.mp block.disjoint) (h.1 hw) (h.2 hw), by
        rintro rfl
        exact ⟨Finset.empty_subset _, Finset.empty_subset _⟩⟩
  have addSubtract :
      (∑ T ∈ L.powerset ∪ R.powerset, (X : ℚ[X]) ^ T.card) + 1 =
        (1 + X) ^ d + (1 + X) ^ d := by
    simpa only [onlyEmpty, Finset.sum_singleton, Finset.card_empty, pow_zero,
      sum_powerset_X_pow, block.leftCard, block.rightCard] using
        (Finset.sum_union_inter (s₁ := L.powerset) (s₂ := R.powerset)
          (f := fun T => (X : ℚ[X]) ^ T.card))
  rw [subsetIndependencePoly, completeBlock_eligible G block, eq_sub_iff_add_eq, two_mul]
  exact addSubtract

private lemma closedSubset_independencePoly_of_balancedBlocks {d : ℕ}
    (dPositive : 0 < d) (blocks : BalancedBipartiteBlocks G d)
    (j : ℕ) (A : Finset V) (size : A.card = 2 * d * j)
    (closed : ∀ a ∈ A, ∀ b, G.Adj a b → b ∈ A) :
    subsetIndependencePoly G A = ((2 : ℚ[X]) * (1 + X) ^ d - 1) ^ j := by
  induction j generalizing A with
  | zero =>
    have empty : A = ∅ := Finset.card_eq_zero.mp (by simpa only [Nat.mul_zero] using size)
    rw [empty, subsetIndependencePoly_empty, pow_zero]
  | succ j ih =>
    have nonempty : A.Nonempty := Finset.card_pos.mp (by rw [size]; positivity)
    obtain ⟨a, aIn⟩ := nonempty
    obtain ⟨L, R, aL, block⟩ := blocks a
    have rightIn : R ⊆ A := fun _ h => closed a aIn _ ((block.adj_iff_mem_right aL).mpr h)
    have leftIn : L ⊆ A := by
      obtain ⟨r, hr⟩ : R.Nonempty := Finset.card_pos.mp (by rwa [block.rightCard])
      exact fun _ h => closed r (rightIn hr) _ ((block.adj_iff_mem_left hr).mpr h)
    let B := L ∪ R
    let C := A \ B
    have Bsub : B ⊆ A := Finset.union_subset leftIn rightIn
    have Bsize : B.card = 2 * d := by
      rw [Finset.card_union_of_disjoint block.disjoint, block.leftCard, block.rightCard, two_mul]
    have Csize : C.card = 2 * d * j := by
      rw [Finset.card_sdiff_of_subset Bsub, size, Bsize, Nat.mul_succ, Nat.add_sub_cancel]
    have Cclosed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C := by
      intro x hx y edge
      obtain ⟨xA, xNotB⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨closed x xA y edge,
        fun yB => xNotB (closedBlock_noCross G block yB edge.symm)⟩
    have noCross : ∀ x ∈ B, ∀ y ∈ C, ¬ G.Adj x y := by
      intro x hx y hy edge
      exact (Finset.mem_sdiff.mp hy).2 (closedBlock_noCross G block hx edge)
    have separated := subsetIndependencePoly_union G
      (Finset.disjoint_sdiff : Disjoint B C) noCross
    rw [Finset.union_sdiff_of_subset Bsub] at separated
    rw [separated, completeBlock_poly G block, ih C Csize Cclosed, pow_succ']

/-- The polynomial of the whole graph actually attains the reference, not
just the envelope of an untouched state. -/
theorem independencePoly_eq_reference_of_balancedBlocks {d M : ℕ}
    (dPositive : 0 < d) (divisible : d ∣ M) (order : Fintype.card V = 2 * M)
    (blocks : BalancedBipartiteBlocks G d) :
    subsetIndependencePoly G univ =
      ((2 : ℚ[X]) * (1 + X) ^ d - 1) ^ (Fintype.card V / (2 * d)) := by
  obtain ⟨j, indexed⟩ := divisible
  have full : Fintype.card V = (2 * d) * j := by rw [order, indexed, Nat.mul_assoc]
  have copies : Fintype.card V / (2 * d) = j := by
    rw [full, Nat.mul_div_cancel_left _ (by positivity)]
  rw [copies]
  exact closedSubset_independencePoly_of_balancedBlocks G dPositive blocks j univ
    (Finset.card_univ.trans full) (fun _ _ _ _ => Finset.mem_univ _)

/-- Attainment at every natural size, including sizes above half the order. -/
theorem independentSetCount_eq_reference_of_balancedBlocks {d M : ℕ}
    (dPositive : 0 < d) (divisible : d ∣ M) (order : Fintype.card V = 2 * M)
    (blocks : BalancedBipartiteBlocks G d) (t : ℕ) :
    (independentSetCount G t : ℚ) =
      (((2 : ℚ[X]) * (1 + X) ^ d - 1) ^ (Fintype.card V / (2 * d))).coeff t := by
  rw [← coeff_subsetIndependencePoly_univ G,
    independencePoly_eq_reference_of_balancedBlocks G dPositive divisible order blocks]

#print axioms subsetIndependencePoly_union
#print axioms independencePoly_eq_reference_of_balancedBlocks
#print axioms independentSetCount_eq_reference_of_balancedBlocks

end KiwiLean.R549

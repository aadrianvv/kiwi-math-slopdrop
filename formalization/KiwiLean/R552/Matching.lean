import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Sym.Sym2.Card
import Mathlib.Algebra.Polynomial.BigOperators

/-! # Finite matchings and their ordinary generating polynomial

Matchings are finite sets of edges in the ambient Sym² vertex type.
This keeps restriction, extension, and comparisons between two edge
sets on the same vertices literal. Equivalences with Mathlib's
matching subgraphs and with independent sets of its line graph are
provided separately.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Polynomial
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} (G : SimpleGraph V)

/-- A finite family of edges, with no vertex repeated across two edges. -/
def IsMatching (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
  ∀ ⦃e⦄, e ∈ M → ∀ ⦃f⦄, f ∈ M → e ≠ f →
    ∀ ⦃v : V⦄, v ∈ e → v ∈ f → False

abbrev Matching := {M : Finset (Sym2 V) // IsMatching G M}

abbrev SizedMatching (k : ℕ) := {M : Finset (Sym2 V) // IsMatching G M ∧ M.card = k}

variable {G}

@[simp] theorem isMatching_empty : IsMatching G ∅ := by
  simp [IsMatching]

theorem IsMatching.mono {M N : Finset (Sym2 V)} (hM : IsMatching G M) (hN : N ⊆ M) :
    IsMatching G N :=
  ⟨fun _ h => hM.1 _ (hN h),fun _ he _ hf => hM.2 (hN he) (hN hf)⟩

theorem IsMatching.eq_of_incident {M : Finset (Sym2 V)} (hM : IsMatching G M)
    {e f : Sym2 V} (he : e ∈ M) (hf : f ∈ M) {v : V} (hve : v ∈ e) (hvf : v ∈ f) :
    e = f := by
  by_contra hn
  exact hM.2 he hf hn hve hvf

variable [DecidableEq V]

/-- The vertices saturated by the matching. -/
def covered (M : Finset (Sym2 V)) : Finset V := M.biUnion Sym2.toFinset

/-- All vertices left available to another matching edge. -/
def free [Fintype V] (M : Finset (Sym2 V)) : Finset V := univ \ covered M

@[simp] theorem mem_covered {v : V} {M : Finset (Sym2 V)} :
    v ∈ covered M ↔ ∃ e ∈ M, v ∈ e := by
  simp [covered]

@[simp] theorem mem_free [Fintype V] {v : V} {M : Finset (Sym2 V)} :
    v ∈ free M ↔ ∀ e ∈ M, v ∉ e := by
  simp [free]

@[simp] theorem covered_empty : covered (V := V) ∅ = ∅ := by simp [covered]

theorem isMatching_insert {M : Finset (Sym2 V)} {e : Sym2 V}
    (hM : IsMatching G M) (he : e ∈ G.edgeSet) (hf : Disjoint e.toFinset (covered M)) :
    IsMatching G (insert e M) := by
  refine ⟨fun i hi => ?_,fun {i} hi {j} hj hn {v} hvi hvj => ?_⟩
  · rcases mem_insert.mp hi with rfl | hi
    · exact he
    · exact hM.1 _ hi
  rcases mem_insert.mp hi with hEq | hIn
  · rcases mem_insert.mp hj with hEq' | hIn'
    · exact hn (hEq.trans hEq'.symm)
    · exact disjoint_left.mp hf (Sym2.mem_toFinset.mpr (hEq ▸ hvi))
        (mem_covered.mpr ⟨_,hIn',hvj⟩)
  · rcases mem_insert.mp hj with hEq | hIn'
    · exact disjoint_left.mp hf (Sym2.mem_toFinset.mpr (hEq ▸ hvj))
        (mem_covered.mpr ⟨_,hIn,hvi⟩)
    · exact hM.2 hIn hIn' hn hvi hvj

theorem covered_card {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    (covered M).card = 2 * M.card := by
  rw [covered,card_biUnion]
  · have hs : ∀ e ∈ M, e.toFinset.card = 2 := fun e he =>
      e.card_toFinset_of_not_isDiag (G.not_isDiag_of_mem_edgeSet (hM.1 e he))
    rw [sum_congr rfl hs, sum_const, smul_eq_mul, mul_comm]
  · intro e he f hf hne
    exact disjoint_left.mpr fun v hve hvf =>
      hM.2 he hf hne (Sym2.mem_toFinset.mp hve) (Sym2.mem_toFinset.mp hvf)

theorem free_card_add [Fintype V] {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    (free M).card + 2 * M.card = Fintype.card V := by
  rw [← covered_card hM]
  simp [free,card_sdiff_add_card_eq_card (subset_univ (covered M))]

section Finite

variable [Fintype V]

noncomputable instance (G : SimpleGraph V) (k : ℕ) : Fintype (SizedMatching G k) :=
  Fintype.ofFinite _

/-- Number of size-`k` matchings in a finite simple graph. -/
def matchingCount (G : SimpleGraph V) (k : ℕ) : ℕ := Nat.card (SizedMatching G k)

omit [DecidableEq V] in
theorem matchingCount_eq_card (G : SimpleGraph V) (k : ℕ) :
    matchingCount G k = Fintype.card (SizedMatching G k) := by
  simp [matchingCount]

omit [DecidableEq V] [Fintype V] in
@[simp] theorem matchingCount_zero (G : SimpleGraph V) : matchingCount G 0 = 1 := by
  classical
  have h : Unique (SizedMatching G 0) :=
    ⟨⟨∅,isMatching_empty,card_empty⟩,fun i => Subtype.ext (Finset.card_eq_zero.mp i.2.2)⟩
  exact Nat.card_unique

theorem matchingCount_eq_zero_of_card_lt (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V < 2*k) : matchingCount G k = 0 := by
  have h : IsEmpty (SizedMatching G k) := ⟨fun i => by
    have := free_card_add i.2.1
    rw [i.2.2] at this
    omega⟩
  exact Nat.card_of_isEmpty

/-- The usual ordinary generating polynomial, including the empty matching. -/
def matchingPolynomial (G : SimpleGraph V) : ℕ[X] :=
  ∑ k ∈ range (Fintype.card V / 2 + 1), Polynomial.monomial k (matchingCount G k)

@[simp] theorem coeff_matchingPolynomial (G : SimpleGraph V) (k : ℕ) :
    (matchingPolynomial G).coeff k = matchingCount G k := by
  rw [matchingPolynomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [sum_ite_eq']
  by_cases hk : k ∈ range (Fintype.card V / 2 + 1)
  · simp [hk]
  · have hlt : Fintype.card V < 2 * k := by simp only [mem_range] at hk; omega
    simp [hk,matchingCount_eq_zero_of_card_lt G hlt]

/-- The one-block reference polynomial, before identifying it with the
actual complete bipartite graph. -/
def blockPolynomial (d : ℕ) : ℕ[X] :=
  ∑ j ∈ range (d+1), Polynomial.monomial j ((d.choose j)^2 * j.factorial)

@[simp] theorem coeff_blockPolynomial (d j : ℕ) :
    (blockPolynomial d).coeff j = (d.choose j)^2 * j.factorial := by
  rw [blockPolynomial,Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [sum_ite_eq']
  by_cases hj : j ∈ range (d+1)
  · simp [hj]
  · have hlt : d < j := by simp only [mem_range] at hj; omega
    simp [hj,Nat.choose_eq_zero_of_lt hlt]

end Finite

end KiwiLean.R552

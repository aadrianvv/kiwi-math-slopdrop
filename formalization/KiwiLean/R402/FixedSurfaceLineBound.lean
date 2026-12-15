module

public import KiwiLean.R402.FixedSurfaceCutRanks
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

/-!
# R402 §5: the line filtration forces the two-cut binomial bound

In K[t]/(p), a subspace stable under multiplication by t is an ideal.
The first and second ladders therefore lose at least one dimension at
each nonzero step inside the guarded ideal-free zeroth image.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KiwiLean.R402.FixedSurfaceLineBound

open FixedSurfaceCutRanks

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- No nonzero ideal is wholly contained in the guarded subspace. -/
def IdealFree (V : Submodule K A) : Prop :=
  ∀ I : Ideal A, I.restrictScalars K ≤ V → I = ⊥

/-- Both 1 and t multiply the smaller space into the next larger one. -/
def ExpandsInto (t : A) (small large : Submodule K A) : Prop :=
  small ≤ large ∧ ∀ v ∈ small, t * v ∈ large

private theorem ideal_of_generator_stable (t : A) (V : Submodule K A)
    (generates : Algebra.adjoin K ({t} : Set A) = ⊤)
    (stable : ∀ v ∈ V, t * v ∈ V) :
    ∃ I : Ideal A, I.restrictScalars K = V := by
  let S : Subalgebra K A :=
    { carrier := {a | ∀ v ∈ V, a * v ∈ V}
      mul_mem' := by
        intro a b ha hb v hv
        change a * b * v ∈ V
        rw [mul_assoc]
        exact ha _ (hb _ hv)
      add_mem' := by
        intro a b ha hb v hv
        change (a + b) * v ∈ V
        rw [add_mul]
        exact V.add_mem (ha _ hv) (hb _ hv)
      algebraMap_mem' := fun c v hv => by
        rw [← Algebra.smul_def]
        exact V.smul_mem c hv
      zero_mem' := fun v _ => by simp
      one_mem' := fun v hv => by simpa only [one_mul] using hv }
  have h_t : t ∈ S := by
    change ∀ v ∈ V, t * v ∈ V
    exact stable
  have adjoin : Algebra.adjoin K ({t} : Set A) ≤ S :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr h_t)
  rw [generates] at adjoin
  let I : Ideal A :=
    { carrier := V
      zero_mem' := V.zero_mem
      add_mem' := fun ha hb => V.add_mem ha hb
      smul_mem' := by
        intro a v hv
        have ha := adjoin (show a ∈ (⊤ : Subalgebra K A) from trivial)
        change ∀ w ∈ V, a * w ∈ V at ha
        exact ha v hv }
  exact ⟨I, by ext v; rfl⟩

/-- The strict enlargement in the proof: a nonzero subspace cannot stabilize
under the generator while staying inside the guarded zeroth image. -/
theorem finrank_lt_of_expandsInto [Module.Finite K A] {t : A}
    (generates : Algebra.adjoin K ({t} : Set A) = ⊤) {guarded small large : Submodule K A}
    (idealFree : IdealFree guarded) (inside : large ≤ guarded)
    (expand : ExpandsInto t small large) (nonzero : small ≠ ⊥) :
    Module.finrank K small < Module.finrank K large := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne expand.1 ?_
  intro equal
  have stable : ∀ v ∈ small, t * v ∈ small := fun v hv => equal.symm ▸ expand.2 v hv
  obtain ⟨I, hI⟩ := ideal_of_generator_stable t small generates stable
  have contained : I.restrictScalars K ≤ guarded := by rwa [hI, equal]
  have zero : I = ⊥ := idealFree I contained
  rw [← hI, zero, Submodule.restrictScalars_bot] at nonzero
  exact nonzero rfl

/-- Within a finite ladder the rank loses at least one at each nonzero step.
The conclusion also records containment in the original guarded space. -/
theorem ladder_bound [Module.Finite K A] {t : A}
    (generates : Algebra.adjoin K ({t} : Set A) = ⊤) {guarded : Submodule K A}
    (idealFree : IdealFree guarded) (W : ℕ → Submodule K A) (L D : ℕ)
    (baseIn : W 0 ≤ guarded) (baseRank : Module.finrank K (W 0) ≤ D)
    (steps : ∀ i < L, ExpandsInto t (W (i + 1)) (W i)) :
    ∀ i ≤ L, W i ≤ guarded ∧ Module.finrank K (W i) ≤ D - i := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨baseIn, by simpa only [Nat.sub_zero] using baseRank⟩
  | succ i ih =>
    intro enough
    have prior := ih (by omega)
    have step := steps i (by omega)
    refine ⟨step.1.trans prior.1, ?_⟩
    by_cases empty : W (i + 1) = ⊥
    · rw [empty, finrank_bot]
      exact Nat.zero_le _
    · have lower := finrank_lt_of_expandsInto generates idealFree prior.1 step empty
      omega

/-- The first moment of a truncated descending binomial ramp. The two cases
n=1,2 give the triangular and tetrahedral bounds in the manuscript. -/
private theorem descending_choose_sum_le (D n L : ℕ) (positive : 0 < n) :
    (∑ j ∈ range L, (D - j + (n - 1)).choose n) ≤ (D + n).choose (n + 1) := by
  let f (j : ℕ) := (D - j + (n - 1)).choose n
  have truncate : (∑ j ∈ range D, f j) = ∑ j ∈ range (max D L), f j := by
    apply sum_subset (range_mono (le_max_left _ _))
    intro i _ hi
    rw [mem_range] at hi
    exact Nat.choose_eq_zero_of_lt (show D - i + (n - 1) < n by omega)
  have block : (∑ j ∈ range D, f j) = (D + n).choose (n + 1) := calc
    _ = ∑ j ∈ range D, f (D - 1 - j) := (sum_range_reflect f D).symm
    _ = ∑ j ∈ range D, (j + n).choose n := by
      apply sum_congr rfl
      intro j j_in
      rw [mem_range] at j_in
      dsimp [f]
      rw [show D - (D - 1 - j) + (n - 1) = j + n by omega]
    _ = _ := by
      cases D with
      | zero => simp [Nat.choose_succ_self]
      | succ D => simpa [Nat.succ_eq_add_one, add_assoc, add_comm, add_left_comm] using
          Nat.sum_range_add_choose D n
  have extend : (∑ j ∈ range L, f j) ≤ ∑ j ∈ range (max D L), f j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (le_max_right _ _)) (fun _ _ _ => Nat.zero_le _)
  rw [← truncate, block] at extend
  exact extend

/-- The precise triangular/tetrahedral sum of the two ladders on the actual line algebra
K[t]/(p). The multiplication inclusions obtained by varying the cuts are supplied,
not replaced by unproved rank inequalities. -/
theorem two_cut_line_sum_le (p : Polynomial K) (monic : p.Monic) (positive : 0 < p.natDegree)
    (W : ℕ → ℕ → Submodule K (AdjoinRoot p)) (l : ℕ)
    (idealFree : IdealFree (W 0 0))
    (outer : ∀ j < l, ExpandsInto (AdjoinRoot.root p) (W (j + 1) 0) (W j 0))
    (inner : ∀ j ≤ l, ∀ i < l - j, ExpandsInto (AdjoinRoot.root p) (W j (i + 1)) (W j i)) :
    (∑ j ∈ range (l + 1), ∑ i ∈ range (l - j + 1), Module.finrank K (W j i)) ≤
      (p.natDegree + 1).choose 3 := by
  let _ : Module.Finite K (AdjoinRoot p) := monic.finite_adjoinRoot
  have lineRank : Module.finrank K (AdjoinRoot p) = p.natDegree := (AdjoinRoot.powerBasis monic.ne_zero).finrank
  let _ : Nontrivial (AdjoinRoot p) := Module.nontrivial_of_finrank_pos (R := K) (lineRank ▸ positive)
  have proper : W 0 0 < ⊤ := lt_top_iff_ne_top.mpr fun eq =>
    top_ne_bot (idealFree (⊤ : Ideal (AdjoinRoot p)) (eq ▸ le_top))
  have firstRank : Module.finrank K (W 0 0) ≤ p.natDegree - 1 := by
    have strict := Submodule.finrank_lt_finrank_of_lt proper
    rw [finrank_top, lineRank] at strict
    omega
  have generates : Algebra.adjoin K ({AdjoinRoot.root p} : Set (AdjoinRoot p)) = ⊤ :=
    AdjoinRoot.adjoinRoot_eq_top
  have outerRanks := ladder_bound generates idealFree (fun j => W j 0) l
    (p.natDegree - 1) le_rfl firstRank outer
  have rowBound (j : ℕ) (hj : j ∈ range (l + 1)) :
      (∑ i ∈ range (l - j + 1), Module.finrank K (W j i)) ≤ ((p.natDegree - 1 - j) + 1).choose 2 := by
    have j_le := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have outer_j := outerRanks j j_le
    have innerRanks := ladder_bound generates idealFree (W j) (l - j)
      (p.natDegree - 1 - j) outer_j.1 outer_j.2 (inner j j_le)
    have pointwise : (∑ i ∈ range (l - j + 1), Module.finrank K (W j i)) ≤
        ∑ i ∈ range (l - j + 1), (p.natDegree - 1 - j - i) :=
      sum_le_sum fun i hi => (innerRanks i (Nat.lt_succ_iff.mp (mem_range.mp hi))).2
    have triangle := descending_choose_sum_le (p.natDegree - 1 - j) 1 (l - j + 1) (by decide)
    exact pointwise.trans (by simpa only [Nat.reduceSub, add_zero, Nat.choose_one_right] using triangle)
  have tetrahedron := descending_choose_sum_le (p.natDegree - 1) 2 (l + 1) (by decide)
  rw [show p.natDegree - 1 + 2 = p.natDegree + 1 by omega] at tetrahedron
  exact (sum_le_sum rowBound).trans tetrahedron

section ActualCuts

variable {B : Type*} [CommRing B] [Algebra K B]

/-- Eq.(11) for the two actual quotient cuts. Dehomogenizing each fixed-degree
second image injectively realises it inside K[t]/(p). The stated no-ideal and
multiplication conditions are exactly the supplies from the general flag and
the line Hermite functional. -/
theorem two_actual_cuts_bound {x : B} (first : HomogeneousCut (K := K) x)
    {y : CutAlgebra x} (second : HomogeneousCut (K := K) y)
    (T : Submodule K B) (l : ℕ) (gradedFirst : T ≤ first.grade l)
    (gradedSecond : ∀ j ≤ l, cutImage first T l j ≤ second.grade (l - j : ℕ))
    (p : Polynomial K) (monic : p.Monic) (positive : 0 < p.natDegree)
    (read : ∀ j i, cutImage second (cutImage first T l j) (l - j) i →ₗ[K] AdjoinRoot p)
    (read_injective : ∀ j i, Function.Injective (read j i))
    (idealFree : IdealFree (read 0 0).range)
    (outer : ∀ j < l, ExpandsInto (AdjoinRoot.root p) (read (j + 1) 0).range (read j 0).range)
    (inner : ∀ j ≤ l, ∀ i < l - j,
      ExpandsInto (AdjoinRoot.root p) (read j (i + 1)).range (read j i).range) :
    Module.finrank K T ≤ (p.natDegree + 1).choose 3 := by
  rw [cut_rank_decomposition first T l gradedFirst]
  calc
    _ = ∑ j ∈ range (l + 1), ∑ i ∈ range (l - j + 1), Module.finrank K (read j i).range := by
      apply sum_congr rfl
      intro j j_in
      rw [cut_rank_decomposition second (cutImage first T l j) (l - j)
        (gradedSecond j (Nat.lt_succ_iff.mp (mem_range.mp j_in)))]
      exact sum_congr rfl fun i _ => (LinearMap.finrank_range_of_inj (read_injective j i)).symm
    _ ≤ _ := two_cut_line_sum_le p monic positive (fun j i => (read j i).range) l idealFree outer inner

end ActualCuts

end

end KiwiLean.R402.FixedSurfaceLineBound

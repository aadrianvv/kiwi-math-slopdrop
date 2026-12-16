import KiwiLean.R552.Codegrees

/-!
# An elementary alternative to the spectral cut in ABSOLUTE §2

Transpose the ordered edge and the ordered pair in the squared adjacency
difference. For u adjacent to a but not b, each neighbor v of u outside
the neighborhood of a contributes at least one. Discarding the other
neighbors costs only an ordered triangle term, already needed in §1.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Switch

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ}

def dirichlet (a b : V) : ℝ :=
  ∑ u, ∑ v ∈ G.neighborFinset u, (sigma G a b u - sigma G a b v)^2

omit [DecidableEq V] in
lemma dirichlet_nonneg (a b : V) : 0 ≤ dirichlet G a b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq V] in
private lemma swap_edge (f : V → V → V → ℝ) :
    (∑ u, ∑ v ∈ G.neighborFinset u, ∑ a, f u v a) =
      ∑ a, ∑ u, ∑ v ∈ G.neighborFinset u, f u v a := by
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_comm

lemma total_discrepancy_eq :
    totalDiscrepancy G = ∑ a, ∑ b, common G a b * dirichlet G a b := by
  unfold totalDiscrepancy discrepancy dirichlet
  rw [swap_edge]
  refine sum_congr rfl fun a _ => ?_
  rw [swap_edge]
  simp only [mul_sum]
  exact sum_congr rfl fun b _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
    by rw [sigma_flip G u v a b]

lemma row_test (hr : G.IsRegularOfDegree d) {u a b : V}
    (hu : u ∈ G.neighborFinset a \ G.neighborFinset b) :
    d - common G a u ≤ ∑ v ∈ G.neighborFinset u, (sigma G a b u - sigma G a b v)^2 := by
  rw [common_symm G u a,← complement_card G hr u a]
  have h1 := (G.mem_neighborFinset a u).mp (mem_sdiff.mp hu).1
  have h2 : ¬ G.Adj b u := fun h => (mem_sdiff.mp hu).2 ((G.mem_neighborFinset b u).mpr h)
  let A := G.neighborFinset u \ G.neighborFinset a
  calc
    _ = ∑ _v ∈ A, (1:ℝ) := by simp [A]
    _ ≤ ∑ v ∈ A, (sigma G a b u - sigma G a b v)^2 := by
      apply sum_le_sum
      intro v hv
      have h3 : ¬G.Adj a v := fun h => (mem_sdiff.mp hv).2 ((G.mem_neighborFinset a v).mpr h)
      by_cases h4 : G.Adj b v <;> norm_num [sigma,h1,h2,h3,h4]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)

lemma pair_test (hr : G.IsRegularOfDegree d) (a b : V) :
    d * (d - common G a b) ≤ dirichlet G a b + ∑ u ∈ G.neighborFinset a, common G a u := by
  let A := G.neighborFinset a \ G.neighborFinset b
  let f (u : V) := ∑ v ∈ G.neighborFinset u, (sigma G a b u - sigma G a b v)^2
  calc
    _ = ∑ _u ∈ A, (d:ℝ) := by simp only [A,sum_const,nsmul_eq_mul,complement_card G hr,mul_comm]
    _ ≤ ∑ u ∈ A, (f u + common G a u) :=
      sum_le_sum fun _ hu => sub_le_iff_le_add.mp (row_test G hr hu)
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add
        (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
        (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun u _ _ => common_nonneg G a u))

theorem codegree_trace (hr : G.IsRegularOfDegree d) :
    (d:ℝ) * deficit G d ≤ totalDiscrepancy G + (d:ℝ)^2 * triangles G := by
  rw [total_discrepancy_eq,deficit,triangles,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [deficitAt,← common_row G hr a,sum_mul,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro b _
  rw [mul_left_comm,← mul_add]
  exact mul_le_mul_of_nonneg_left (pair_test G hr a b) (common_nonneg G a b)

#print axioms total_discrepancy_eq
#print axioms codegree_trace
end KiwiLean.R552.Switch

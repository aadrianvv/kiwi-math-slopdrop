import KiwiLean.P7a.Basic

/-!
The degree and triangle estimates in §2. We sum over ordered edges. In
particular, the sum of their codegrees counts each triangle six times.
-/

namespace KiwiLean.P7a
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of vertices adjacent to both endpoints or to neither. -/
private noncomputable def agreement (x y : V) : ℝ :=
  size V + 2 * codeg G x y - deg G x - deg G y

private lemma agreement_nonneg (x y : V) : 0 ≤ agreement G x y := by
  let A := G.neighborFinset x
  let B := G.neighborFinset y
  have h : #A + #B ≤ Fintype.card V + 2 * #(A ∩ B) := by
    have := card_le_univ (A ∪ B)
    have := card_union_add_card_inter A B
    omega
  unfold agreement
  have h' : deg G x + deg G y ≤ size V + 2 * codeg G x y := by
    unfold deg size codeg
    exact_mod_cast h
  linarith

/-- Among any three adjacency bits, at least two agree. The cardinality
proof uses inclusion-exclusion for three neighborhoods. -/
private lemma agreement_three (x y z : V) :
    size V ≤ agreement G x y + agreement G x z + agreement G y z := by
  let A := G.neighborFinset x
  let B := G.neighborFinset y
  let C := G.neighborFinset z
  have h : #A + #B + #C ≤ Fintype.card V + #(A ∩ B) + #(A ∩ C) + #(B ∩ C) := by
    have h₁ := card_union_add_card_inter A B
    have h₂ := card_union_add_card_inter (A ∪ B) C
    rw [union_inter_distrib_right] at h₂
    have h₃ := card_le_univ (A ∪ B ∪ C)
    have h₄ := card_union_le (A ∩ C) (B ∩ C)
    omega
  have h' : deg G x + deg G y + deg G z ≤
      size V + codeg G x y + codeg G x z + codeg G y z := by
    unfold deg size codeg
    exact_mod_cast h
  unfold agreement
  linarith

omit [DecidableEq V] in
private lemma swap_arcs (F : V → V → ℝ) :
    (∑ x : V, ∑ y ∈ G.neighborFinset x, F x y) =
      ∑ x : V, ∑ y ∈ G.neighborFinset x, F y x := by
  simp_rw [SimpleGraph.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  simp only [G.adj_comm y x]

private noncomputable def tripleSum (F : V → V → V → ℝ) : ℝ :=
  ∑ x : V, ∑ y ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, F x y z

private lemma tripleSum_swap_left (F : V → V → V → ℝ) :
    tripleSum G F = tripleSum G fun x y z ↦ F y x z := by
  unfold tripleSum
  rw [swap_arcs]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [inter_comm]

private lemma tripleSum_swap_right (F : V → V → V → ℝ) :
    tripleSum G F = tripleSum G fun x y z ↦ F x z y := by
  unfold tripleSum
  refine sum_congr rfl fun x _ ↦ ?_
  simp_rw [← filter_mem_eq_inter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
  simp only [SimpleGraph.mem_neighborFinset, G.adj_comm z y]

private lemma count_agreements :
    size V * (∑ x : V, ∑ y ∈ G.neighborFinset x, codeg G x y) ≤
      3 * (∑ x : V, ∑ y ∈ G.neighborFinset x, codeg G x y * agreement G x y) := by
  have h : tripleSum G (fun _ _ _ ↦ size V) ≤
      tripleSum G (fun x y _ ↦ agreement G x y) +
      tripleSum G (fun x _ z ↦ agreement G x z) +
      tripleSum G (fun _ y z ↦ agreement G y z) := by
    unfold tripleSum
    simp only [← sum_add_distrib]
    exact sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ sum_le_sum fun z _ ↦
      agreement_three G x y z
  rw [tripleSum_swap_left G (fun _ y z ↦ agreement G y z),
      ← tripleSum_swap_right G (fun x y _ ↦ agreement G x y)] at h
  unfold tripleSum at h
  simp only [sum_const, nsmul_eq_mul, ← sum_mul] at h
  unfold codeg
  linarith only [h]

omit [DecidableEq V] in
private lemma degree_total :
    (∑ x : V, deg G x) = 2 * edges G := by
  unfold deg edges
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private lemma agreement_total :
    (∑ x : V, ∑ y ∈ G.neighborFinset x, agreement G x y) =
      2 * size V * edges G +
      2 * (∑ x : V, ∑ y ∈ G.neighborFinset x, codeg G x y) -
      2 * (∑ x : V, deg G x ^ 2) := by
  have hs : (∑ x : V, ∑ _y ∈ G.neighborFinset x, deg G x) =
      ∑ x : V, deg G x ^ 2 := by
    simp only [sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, deg, sq]
  have hn : (∑ x : V, ∑ _y ∈ G.neighborFinset x, size V) = 2 * edges G * size V := by
    rw [← degree_total, sum_mul]
    simp only [sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, deg]
  unfold agreement
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [swap_arcs G (fun _ y ↦ deg G y), hs, hn]
  ring

/-- Inequality (3), with the triangle count expressed as the total ordered
edge codegree divided by six. -/
theorem book_triangle_inequality {b : ℝ} (hB : BookBound G b) :
    b * ((∑ x : V, deg G x ^ 2) - size V * edges G) ≤
      (6 * b - size V) * ((∑ x : V, ∑ y ∈ G.neighborFinset x, codeg G x y) / 6) := by
  have h : (∑ x : V, ∑ y ∈ G.neighborFinset x, codeg G x y * agreement G x y) ≤
      b * (∑ x : V, ∑ y ∈ G.neighborFinset x, agreement G x y) := by
    simp only [mul_sum]
    exact sum_le_sum fun x _ ↦ sum_le_sum fun y hy ↦
      mul_le_mul_of_nonneg_right (hB x y (by simpa using hy)) (agreement_nonneg G x y)
  rw [agreement_total] at h
  linarith only [h, count_agreements G]

omit [DecidableEq V] in
private lemma variance_identity :
    (∑ x : V, (deg G x - size V / 2) ^ 2) =
      (∑ x : V, deg G x ^ 2) - 2 * size V * edges G + size V ^ 3 / 4 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    degree_total, sum_const, nsmul_eq_mul, card_univ]
  unfold size
  ring

/-- The degree variance is bounded in terms of the exact edge deficit. -/
theorem variance_deficit_bound {b : ℝ} (hB : BookBound G b)
    (hb : 0 < b) (hsmall : 6 * b ≤ size V) :
    (∑ x : V, (deg G x - size V / 2) ^ 2) ≤ size V * (size V ^ 2 / 4 - edges G) := by
  have ht : 0 ≤ (∑ x : V, ∑ y ∈ G.neighborFinset x, codeg G x y) :=
    sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ by unfold codeg; positivity
  have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsmall)
    (div_nonneg ht (by norm_num : (0 : ℝ) ≤ 6))
  have hd := nonpos_of_mul_nonpos_right ((book_triangle_inequality G hB).trans h) hb
  rw [variance_identity]
  linarith only [hd]

/-- Both estimates following (3), with the second written in terms of
the ordered edge codegrees to facilitate averaging over vertices. -/
theorem variance_triangle_bounds {b f : ℝ} (hB : BookBound G b)
    (hb : 0 < b) (hsmall : 6 * b ≤ size V)
    (hm : size V ^ 2 / 4 - f * size V ≤ edges G) :
    (∑ x : V, (deg G x - size V / 2) ^ 2) ≤ f * size V ^ 2 ∧
    (size V - 6 * b) * (∑ x : V, ∑ y ∈ G.neighborFinset x, codeg G x y) ≤
      6 * b * f * size V ^ 2 := by
  have hn : 0 ≤ size V := by unfold size; positivity
  have h₂ := mul_le_mul_of_nonneg_left hm hn
  constructor
  · exact (variance_deficit_bound G hB hb hsmall).trans (by linarith only [h₂])
  · have hv : 0 ≤ ∑ x : V, (deg G x - size V / 2) ^ 2 :=
      sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [variance_identity] at hv
    have h₃ : -(f * size V ^ 2) ≤ (∑ x : V, deg G x ^ 2) - size V * edges G := by
      linarith only [h₂, hv]
    linarith only [book_triangle_inequality G hB, mul_le_mul_of_nonneg_left h₃ hb.le]

end KiwiLean.P7a

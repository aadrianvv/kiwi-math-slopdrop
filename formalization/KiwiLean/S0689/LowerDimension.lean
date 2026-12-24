module

public import KiwiLean.S0689.Dimension

@[expose] public section

namespace KiwiLean.S0689.Weighted

noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped Topology

noncomputable def coordinateStep (A : PositiveWeights) (x : Seq A) (i n : ℕ) : Seq A :=
  x + ofFinsupp A (Finsupp.single i n)

theorem coordinateStep_zero (A : PositiveWeights) (x : Seq A) (i : ℕ) :
    coordinateStep A x i 0 = x := by
  simp [coordinateStep]

theorem coordinateStep_sub_zero (A : PositiveWeights) (x : Seq A) (i n : ℕ) :
    coordinateStep A x i n - x = ofFinsupp A (Finsupp.single i n) := by
  simp [coordinateStep]

theorem coordinateStep_sub_succ (A : PositiveWeights) (x : Seq A) (i n : ℕ) :
    coordinateStep A x i (n + 1) - coordinateStep A x i n =
      ofFinsupp A (Finsupp.single i 1) := by
  apply Seq.ext
  funext j
  by_cases h : i = j <;> simp [coordinateStep, h, Nat.cast_add, Nat.cast_one]

theorem dist_coordinateStep (A : PositiveWeights) (x : Seq A) (i n : ℕ) :
    dist (coordinateStep A x i n) x = A.coeff i * (n : ℝ) := by
  rw [dist_eq_norm, coordinateStep_sub_zero, norm_seq]
  change weightedNorm A (fun j => Finsupp.single i (n : ℤ) j) = _
  rw [weightedNorm_ofFinsupp]
  by_cases hn : n = 0
  · subst n
    simp [General.representationCost, Finsupp.sum]
  · rw [General.representationCost_eq_sum_real,
      Finsupp.support_single i (by exact_mod_cast hn)]
    simp [abs_of_nonneg (show 0 ≤ (n : ℝ) by positivity)]

theorem dist_coordinateStep_succ (A : PositiveWeights) (x : Seq A) (i n : ℕ) :
    dist (coordinateStep A x i (n + 1)) (coordinateStep A x i n) = A.coeff i := by
  rw [dist_eq_norm, coordinateStep_sub_succ, norm_seq]
  change weightedNorm A (fun j => Finsupp.single i (1 : ℤ) j) = _
  rw [weightedNorm_ofFinsupp]
  simp [General.representationCost, Finsupp.sum]

theorem exists_coordinateStep_notMem_of_bounded {A : PositiveWeights} {U : Set (Seq A)}
    (hbounded : Bornology.IsBounded U) (x : Seq A) (i : ℕ) :
    ∃ n : ℕ, coordinateStep A x i n ∉ U := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_ball x).mp hbounded
  obtain ⟨N, hN⟩ := exists_nat_gt (C / A.coeff i)
  refine ⟨N, ?_⟩
  intro hmem
  have hlt := hC hmem
  rw [Metric.mem_ball, dist_coordinateStep] at hlt
  have hN' : C / A.coeff i < (N : ℝ) := by exact_mod_cast hN
  have hlt' := (div_lt_iff₀ (A.pos i)).mp hN'
  linarith

theorem exists_boundary_pair_dist_lt_of_bounded
    {A : PositiveWeights} (hA : Tendsto A.coeff atTop (𝓝 0))
    {U : Set (Seq A)} (hbounded : Bornology.IsBounded U) {x : Seq A} (hx : x ∈ U)
    {η : ℝ} (hη : 0 < η) :
    ∃ u v : Seq A, u ∈ U ∧ v ∉ U ∧ dist u v < η := by
  classical
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hA η hη
  have hi := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_pos (A.pos N)] at hi
  have hex := exists_coordinateStep_notMem_of_bounded hbounded x N
  let n := Nat.find hex
  have hn : coordinateStep A x N n ∉ U := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h
    apply hn
    rw [h, coordinateStep_zero]
    exact hx
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  rw [hm, Nat.succ_eq_add_one] at hn
  have hprev : coordinateStep A x N m ∈ U := by
    by_contra hnot
    have hle := Nat.find_min' hex (m := m) hnot
    dsimp [n] at hm
    omega
  refine ⟨coordinateStep A x N m, coordinateStep A x N (m + 1), hprev, ?_, ?_⟩
  · exact hn
  · rw [dist_comm (coordinateStep A x N m) (coordinateStep A x N (m + 1)),
      dist_coordinateStep_succ]
    exact hi

theorem not_cauchySeq_of_isClopen_separation
    {X : Type*} [MetricSpace X] [CompleteSpace X] {U : Set X} (hU : IsClopen U)
    {x y : ℕ → X} (hxC : CauchySeq x) (hyC : CauchySeq y)
    (hx : ∀ n, x n ∈ U) (hy : ∀ n, y n ∉ U)
    (hxy : Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 0)) : False := by
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hxC
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hyC
  have habdist : Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 (dist a b)) := ha.dist hb
  have hab : a = b := by
    apply dist_eq_zero.mp
    exact tendsto_nhds_unique habdist hxy
  subst b
  have haU : a ∈ U := hU.1.mem_of_tendsto ha (Eventually.of_forall hx)
  have haUc : a ∈ Uᶜ := hU.compl.1.mem_of_tendsto hb (Eventually.of_forall hy)
  exact haUc haU

#print axioms KiwiLean.S0689.Weighted.not_cauchySeq_of_isClopen_separation
#print axioms KiwiLean.S0689.Weighted.dist_coordinateStep_succ
#print axioms KiwiLean.S0689.Weighted.exists_boundary_pair_dist_lt_of_bounded

end

end KiwiLean.S0689.Weighted

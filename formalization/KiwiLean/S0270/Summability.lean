module

public import KiwiLean.S0270.Recurrence
public import KiwiLean.S0270.Refinement
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace KiwiLean.S0270

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma summable_avoid_mul_of_geometric {P : V → V → ℝ} {W : Finset V} {y : V}
    {C q : ℝ} (hP : ∀ x z, 0 ≤ P x z) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ n u z, avoid P W n u z * P z y ≤ C * q ^ n) (u z : V) :
    Summable fun n ↦ avoid P W n u z * P z y := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (avoid_nonneg hP W n u z) (hP z y)) (fun n ↦ hbound n u z) ?_
  exact (summable_geometric_of_lt_one hq0 hq1).mul_left C

lemma tsum_avoid_mul_le_of_geometric {P : V → V → ℝ} {W : Finset V} {y : V}
    {C q : ℝ} (hP : ∀ x z, 0 ≤ P x z) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ n u z, avoid P W n u z * P z y ≤ C * q ^ n) (u z : V) :
    (∑' n, avoid P W n u z * P z y) ≤ C * (1 - q)⁻¹ := by
  have hsmall := summable_avoid_mul_of_geometric hP hq0 hq1 hbound u z
  have hbig := (summable_geometric_of_lt_one hq0 hq1).mul_left C
  calc
    (∑' n, avoid P W n u z * P z y) ≤ ∑' n, C * q ^ n :=
      Summable.tsum_le_tsum (fun n ↦ hbound n u z) hsmall hbig
    _ = C * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]

lemma hitOutside_le_of_geometric {P : V → V → ℝ} {W : Finset V} {x y : V}
    {C q : ℝ} (hP : ∀ u z, 0 ≤ P u z) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ n u z, avoid P W n u z * P z y ≤ C * q ^ n) :
    hitOutside P W x y ≤ (Fintype.card V : ℝ) * (C * (1 - q)⁻¹) := by
  classical
  unfold hitOutside
  calc
    (∑ z : V, ∑' n, avoid P W n x z * P z y) ≤
        ∑ _z : V, C * (1 - q)⁻¹ := by
      apply Finset.sum_le_sum
      intro z _
      exact tsum_avoid_mul_le_of_geometric hP hq0 hq1 hbound x z
    _ = (Fintype.card V : ℝ) * (C * (1 - q)⁻¹) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.card_univ]

lemma hitOutside_eq_traceKernel_of_geometric {P : V → V → ℝ} {W : Finset V}
    {x y : V} {C q : ℝ} (hP : ∀ u z, 0 ≤ P u z) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ n u z, avoid P W n u z * P z y ≤ C * q ^ n)
    (hx : x ∉ W) (hy : y ∈ W) :
    hitOutside P W x y = traceKernel P W x y := by
  apply hitOutside_eq_traceKernel_of_summable _ hx hy
  intro u z
  exact summable_avoid_mul_of_geometric hP hq0 hq1 hbound u z

end

end KiwiLean.S0270

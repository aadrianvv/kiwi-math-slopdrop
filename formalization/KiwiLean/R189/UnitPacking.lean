module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # The unit separated Euclidean packing bound for Gaussian initialization -/

namespace KiwiLean.R189.UnitPacking

open Metric MeasureTheory MeasureTheory.Measure Set Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem card_le_of_unit_separated_finset (S : Finset E) {R : ℝ} (radius : 0 ≤ R)
    (within : ∀ x ∈ S, ‖x‖ ≤ R)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y)
    (μ : Measure E) [IsAddHaarMeasure μ] :
    (S.card : ℝ) ≤ (2*R+1)^finrank ℝ E := by
  have pair : (↑S : Set E).PairwiseDisjoint (fun x => ball x (1/2)) := by
    intro x hx y hy ne
    apply Set.disjoint_left.mpr
    intro z zx zy
    have triangle := dist_triangle_right x y z
    rw [dist_comm x z, dist_comm y z] at triangle
    rw [mem_ball] at zx zy
    linarith [sep x hx y hy ne]
  have inside : (⋃ x ∈ S, ball x (1/2)) ⊆ ball (0 : E) (R+1/2) := by
    intro z h
    obtain ⟨x,hx,zx⟩ := Set.mem_iUnion₂.mp h
    rw [mem_ball, dist_zero_right] at *
    have triangle := dist_triangle z x 0
    rw [dist_zero_right, dist_zero_right] at triangle
    linarith [within x hx]
  have mono := measureReal_mono (μ:=μ) inside (measure_ball_lt_top (μ:=μ)).ne
  rw [measureReal_biUnion_finset pair (fun _ _ => isOpen_ball.measurableSet)
    (fun _ _ => (measure_ball_lt_top (μ:=μ)).ne)] at mono
  have scaling (x : E) {s : ℝ} (pos : 0 < s) :
      μ.real (ball x (s*(1/2))) = s^finrank ℝ E * μ.real (ball (0 : E) (1/2)) := by
    rw [measureReal_def, addHaar_ball_mul_of_pos _ _ pos, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
  have half_constant (x : E) : μ.real (ball x (1/2)) = μ.real (ball (0 : E) (1/2)) := by
    simpa using scaling x zero_lt_one
  simp only [half_constant, Finset.sum_const, nsmul_eq_mul] at mono
  have bigPos : 0 < 2*R+1 := by linarith
  have rad : R+1/2 = (2*R+1)*(1/2) := by linarith
  rw [rad, scaling (0:E) bigPos] at mono
  exact le_of_mul_le_mul_right mono (ENNReal.toReal_pos (measure_ball_pos μ _ (by norm_num)).ne'
      (measure_ball_lt_top (μ:=μ)).ne)

theorem lattice_closedBall_ncard_le (L : Submodule ℤ E) [DiscreteTopology L]
    (floor : ∀ x : L, x ≠ 0 → 1 ≤ ‖x.1‖) {R : ℝ} (radius : 0 ≤ R)
    (μ : Measure E) [IsAddHaarMeasure μ] :
    (((closedBall (0:E) R ∩ (L : Set E)).ncard : ℕ) : ℝ) ≤ (2*R+1)^finrank ℝ E := by
  classical
  let B := closedBall (0:E) R ∩ (L : Set E)
  have closed : IsClosed (L : Set E) := by
    change IsClosed (L.toAddSubgroup : Set E)
    exact AddSubgroup.isClosed_of_discreteTopology
  have finite : B.Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete isBounded_closedBall closed
  rw [Set.ncard_eq_toFinset_card _ finite]
  apply card_le_of_unit_separated_finset finite.toFinset radius _ _ μ
  · intro x hx
    exact mem_closedBall_zero_iff.mp (finite.mem_toFinset.mp hx).1
  · intro x hx y hy ne
    have xL : x ∈ L := (finite.mem_toFinset.mp hx).2
    have yL : y ∈ L := (finite.mem_toFinset.mp hy).2
    rw [dist_eq_norm]
    exact floor ⟨x-y, L.sub_mem xL yL⟩ (fun h => ne (sub_eq_zero.mp (congrArg Subtype.val h)))

end KiwiLean.R189.UnitPacking

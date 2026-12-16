import KiwiLean.R192.MarkedStableLaplace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.GCongr

/-!
# R192 (1): stable rank-one matrix and its quadratic-form Laplace transform

The same marked cloud is used for every coordinate. The trace-size jump
sum dominates every matrix entry, so coordinate sums and the finite
quadratic-form contractions can be interchanged almost surely.
-/

set_option autoImplicit false

open MeasureTheory BigOperators
open scoped Matrix

namespace KiwiLean.R192.StableMatrixLaplace

open PositiveStableLaw SigmaFinitePoissonLaplace MarkedStableLaplace

variable {A ι : Type*} [MeasurableSpace A] [Nonempty A] [Fintype ι]

/-- A directional contribution of one marked jump. -/
def rankOne (direction : A → ι → ℝ) (z : ℝ × A) : Matrix ι ι ℝ :=
  Matrix.of (fun i j => (direction z.2 i * direction z.2 j) * mark z.1)

/-- Sum the finitely many rank-one terms sampled in stratum `n`. -/
def matrixPiece (direction : A → ι → ℝ) (n : ℕ) (η : Cloud (ℝ × A)) : Matrix ι ι ℝ :=
  ∑ k ∈ Finset.range (η n).1, rankOne direction ((η n).2 k)

/-- The pointwise real matrix obtained by summing each entry of the
same cloud. The summability theorem below justifies these real sums. -/
noncomputable def matrixSum (direction : A → ι → ℝ) (η : Cloud (ℝ × A)) : Matrix ι ι ℝ :=
  Matrix.of (fun i j => ∑' n, matrixPiece direction n η i j)

def qform (x : ι → ℝ) (M : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, x i * M i j * x j

theorem qform_eq (x : ι → ℝ) (M : Matrix ι ι ℝ) :
    qform x M = x ⬝ᵥ (M *ᵥ x) := by
  simp [qform, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

omit [MeasurableSpace A] [Nonempty A] in
/-- A single rank-one term contributes the square of the projection. -/
theorem qform_rankOne (direction : A → ι → ℝ) (x : ι → ℝ) (z : ℝ × A) :
    qform x (rankOne direction z) = observable (fun u => (x ⬝ᵥ direction u) ^ 2) z := by
  change (∑ i, ∑ j, x i * ((direction z.2 i * direction z.2 j) * mark z.1) * x j) =
    ((∑ i, x i * direction z.2 i) ^ 2) * mark z.1
  rw [pow_two, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  change x i * ((direction z.2 i * direction z.2 j) * mark z.1) * x j =
    (x i * direction z.2 i * (x j * direction z.2 j)) * mark z.1
  ring

private theorem qform_add (x : ι → ℝ) (M N : Matrix ι ι ℝ) :
    qform x (M + N) = qform x M + qform x N := by
  simp [qform, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem qform_sum {K : Type*} (x : ι → ℝ) (s : Finset K) (M : K → Matrix ι ι ℝ) :
    qform x (∑ k ∈ s, M k) = ∑ k ∈ s, qform x (M k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qform]
  | insert a s ha ih => simp only [Finset.sum_insert ha, qform_add, ih]

omit [MeasurableSpace A] [Nonempty A] in
theorem qform_piece (direction : A → ι → ℝ) (x : ι → ℝ) (n : ℕ) (η : Cloud (ℝ × A)) :
    qform x (matrixPiece direction n η) =
      stratumSum (observable (fun u => (x ⬝ᵥ direction u) ^ 2)) n η := by
  rw [matrixPiece, qform_sum]
  simp only [qform_rankOne, stratumSum, FiniteMarkedPoisson.markedSum]

/-- The majorizing size sum is finite almost surely, with no
non-degeneracy assumption on the finite direction measure. -/
theorem summable_size_ae (ν : Measure A) [IsFiniteMeasure ν] {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) :
    ∀ᵐ η ∂markedCloud ν α, Summable (fun n => stratumSum (fun z : ℝ × A => mark z.1) n η) := by
  have eq : observable (fun _ : A => 1) = (fun z : ℝ × A => mark z.1) := by
    funext z
    simp [observable]
  rw [← eq]
  exact summable_marked_ae ν hα hα₁ measurable_const (fun _ => zero_le_one)
    (integrable_const ((1 : ℝ) ^ α))

omit [MeasurableSpace A] [Nonempty A] [Fintype ι] in
/-- If directions lie coordinatewise in [-1,1], all signed entries
are dominated by the same scalar sum of jump sizes. In particular
this holds for Euclidean unit directions. -/
theorem summable_entry (direction : A → ι → ℝ)
    (bounded : ∀ u i, |direction u i| ≤ 1) {η : Cloud (ℝ × A)}
    (size : Summable (fun n => stratumSum (fun z : ℝ × A => mark z.1) n η)) (i j : ι) :
    Summable (fun n => matrixPiece direction n η i j) := by
  refine Summable.of_norm_bounded size fun n => ?_
  rw [matrixPiece, Matrix.sum_apply, stratumSum, FiniteMarkedPoisson.markedSum]
  apply norm_sum_le_of_le
  intro k _
  rw [Real.norm_eq_abs]
  let z := (η n).2 k
  change |(direction z.2 i * direction z.2 j) * mark z.1| ≤ mark z.1
  rw [abs_mul, abs_mul, abs_of_nonneg (mark_nonneg _)]
  apply mul_le_of_le_one_left (mark_nonneg _)
  calc
    |direction z.2 i| * |direction z.2 j| ≤ |direction z.2 i| :=
      mul_le_of_le_one_right (abs_nonneg _) (bounded _ _)
    _ ≤ 1 := bounded _ _

omit [MeasurableSpace A] [Nonempty A] in
theorem qform_matrixSum (direction : A → ι → ℝ) {η : Cloud (ℝ × A)}
    (entries : ∀ i j : ι, Summable (fun n => matrixPiece direction n η i j)) (x : ι → ℝ) :
    qform x (matrixSum direction η) = ∑' n, qform x (matrixPiece direction n η) := by
  let t (i j : ι) (n : ℕ) := x i * matrixPiece direction n η i j * x j
  have s (i j : ι) : Summable (t i j) := ((entries i j).mul_left (x i)).mul_right (x j)
  have ss (i : ι) : Summable (fun n => ∑ j : ι, t i j n) :=
    summable_sum (fun j _ => s i j)
  change (∑ i : ι, ∑ j : ι, x i * (∑' n, matrixPiece direction n η i j) * x j) =
    ∑' n, ∑ i : ι, ∑ j : ι, t i j n
  rw [Summable.tsum_finsetSum (fun i _ => ss i)]
  simp_rw [Summable.tsum_finsetSum (fun j _ => s _ j)]
  simp only [t, tsum_mul_right, tsum_mul_left]

omit [Nonempty A] in
private theorem projection_integrable (ν : Measure A) [IsFiniteMeasure ν]
    (direction : A → ι → ℝ) (dm : ∀ i, Measurable (fun u => direction u i))
    (bounded : ∀ u i, |direction u i| ≤ 1) (α : ℝ) (hα : 0 ≤ α) (x : ι → ℝ) :
    Integrable (fun u => ((x ⬝ᵥ direction u)^2) ^ α) ν := by
  let R := ∑ i : ι, |x i|
  have bm : Measurable (fun u => (x ⬝ᵥ direction u)^2) :=
    (Finset.measurable_sum Finset.univ (fun i _ => (dm i).const_mul (x i))).pow_const 2
  have bp (u : A) : |x ⬝ᵥ direction u| ≤ R := by
    unfold dotProduct
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (bounded _ _)
  have powBound (u : A) : (x ⬝ᵥ direction u)^2 ≤ R^2 := by
    rw [← sq_abs (x ⬝ᵥ direction u)]
    exact pow_le_pow_left₀ (abs_nonneg _) (bp u) 2
  refine (integrable_const ((R ^ (2 : ℕ)) ^ α)).mono' (bm.pow_const α).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
  exact Real.rpow_le_rpow (sq_nonneg _) (powBound u) hα

/-- Equation (1): the actual rank-one matrix has the required
quadratic-form Laplace transform for all real test vectors. -/
theorem matrix_laplace (ν : Measure A) [IsFiniteMeasure ν] {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (direction : A → ι → ℝ)
    (dm : ∀ i, Measurable (fun u => direction u i))
    (bounded : ∀ u i, |direction u i| ≤ 1) (x : ι → ℝ) :
    (∫ η, Real.exp (-(qform x (matrixSum direction η))) ∂markedCloud ν α) =
      Real.exp (-(∫ u, ((x ⬝ᵥ direction u)^2) ^ α ∂ν)) := by
  let b (u : A) := (x ⬝ᵥ direction u)^2
  have bm : Measurable b :=
    (Finset.measurable_sum Finset.univ (fun i _ => (dm i).const_mul (x i))).pow_const 2
  have lap := marked_sum_laplace ν hα hα₁ bm
    (fun u => sq_nonneg (x ⬝ᵥ direction u))
    (projection_integrable ν direction dm bounded α hα.le x) (c := 1) zero_le_one
  rw [Real.one_rpow, one_mul] at lap
  refine Eq.trans (integral_congr_ae ?_) lap
  filter_upwards [summable_size_ae ν hα hα₁] with η hs
  rw [qform_matrixSum direction (summable_entry direction bounded hs) x, one_mul]
  simp only [qform_piece, b]

/-- Literal matrix/vector and absolute-power notation of the manuscript. -/
theorem matrix_laplace_eq_one (ν : Measure A) [IsFiniteMeasure ν] {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (direction : A → ι → ℝ)
    (dm : ∀ i, Measurable (fun u => direction u i))
    (bounded : ∀ u i, |direction u i| ≤ 1) (x : ι → ℝ) :
    (∫ η, Real.exp (-(x ⬝ᵥ ((matrixSum direction η) *ᵥ x))) ∂markedCloud ν α) =
      Real.exp (-(∫ u, |x ⬝ᵥ direction u| ^ (2 * α) ∂ν)) := by
  have power (t : ℝ) : (t ^ 2) ^ α = |t| ^ ((2 : ℝ) * α) := by
    rw [Real.rpow_mul (abs_nonneg t)]
    norm_num [sq_abs]
  simp only [← qform_eq, ← power]
  exact matrix_laplace ν hα hα₁ direction dm bounded x

end KiwiLean.R192.StableMatrixLaplace

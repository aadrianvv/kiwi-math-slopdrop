import KiwiLean.R192.StableMatrixLaplace
import KiwiLean.R192.StableCloudSupport

/-!
# R192 §1: positive definiteness of the actual stable matrix

The sampled directions hit every support neighborhood. A vector
whose scalar projection is nonzero somewhere on the support sees a
strictly positive quadratic term. The projection of a nonzero
vector cannot vanish on a spanning support.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped Matrix

namespace KiwiLean.R192.StableMatrixPositive

open PositiveStableLaw SigmaFinitePoissonLaplace MarkedStableLaplace StableMatrixLaplace
  StableCloudSupport

variable {A ι : Type*} [MeasurableSpace A] [Nonempty A] [Fintype ι]

omit [MeasurableSpace A] [Nonempty A] [Fintype ι] in
theorem matrixSum_hermitian (direction : A → ι → ℝ) (η : Cloud (ℝ × A)) :
    (matrixSum direction η).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  rw [star_trivial]
  change (∑' n, matrixPiece direction n η j i) = ∑' n, matrixPiece direction n η i j
  congr 1
  funext n
  simp only [matrixPiece, Matrix.sum_apply, rankOne, Matrix.of_apply]
  exact Finset.sum_congr rfl fun k _ => by
    rw [mul_comm (direction ((η n).2 k).2 j) (direction ((η n).2 k).2 i)]

omit [MeasurableSpace A] [Nonempty A] in
private theorem nonzero_projection (direction : A → ι → ℝ) (T : Set A)
    (span : Submodule.span ℝ (direction '' T) = ⊤) {x : ι → ℝ} (nonzero : x ≠ 0) :
    ∃ u ∈ T, x ⬝ᵥ direction u ≠ 0 := by
  classical
  by_contra failure
  let L : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => x ⬝ᵥ v
      map_add' := dotProduct_add x
      map_smul' := fun c v => dotProduct_smul c x v }
  have le : Submodule.span ℝ (direction '' T) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro v ⟨u, hu, rfl⟩
    exact LinearMap.mem_ker.mpr (by
      change x ⬝ᵥ direction u = 0
      by_contra nz
      exact failure ⟨u, hu, nz⟩)
  have own : x ∈ L.ker := le (span ▸ Submodule.mem_top)
  exact nonzero (dotProduct_self_eq_zero.mp (LinearMap.mem_ker.mp own))

omit [MeasurableSpace A] [Nonempty A] in
private theorem summable_qform (direction : A → ι → ℝ) (η : Cloud (ℝ × A))
    (entries : ∀ i j : ι, Summable (fun n => matrixPiece direction n η i j)) (x : ι → ℝ) :
    Summable (fun n => qform x (matrixPiece direction n η)) := by
  unfold qform
  exact summable_sum fun i _ => summable_sum fun j _ =>
    ((entries i j).mul_left (x i)).mul_right (x j)

variable [TopologicalSpace A] [SecondCountableTopology A] [OpensMeasurableSpace A]

/-- Almost-sure positive definiteness in Mathlib's native matrix
sense, under the actual spanning-support assumption. -/
theorem matrix_posDef_ae (ν : Measure A) [IsFiniteMeasure ν] {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (direction : A → ι → ℝ)
    (continuousDirection : ∀ i, Continuous (fun u => direction u i))
    (bounded : ∀ u i, |direction u i| ≤ 1)
    (span : Submodule.span ℝ (direction '' ν.support) = ⊤) :
    ∀ᵐ η ∂markedCloud ν α, (matrixSum direction η).PosDef := by
  filter_upwards [summable_size_ae ν hα hα₁, hits_open_of_support_ae ν hα hα₁] with η size hit
  have entries := summable_entry direction bounded size
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨matrixSum_hermitian direction η, ?_⟩
  intro x nx
  rw [star_trivial, ← qform_eq, qform_matrixSum direction entries x]
  let U : Set A := {u | x ⬝ᵥ direction u ≠ 0}
  have dotContinuous : Continuous (fun u => x ⬝ᵥ direction u) :=
    continuous_finsetSum Finset.univ (fun i _ => continuous_const.mul (continuousDirection i))
  have openU : IsOpen U :=
    (isClosed_singleton (x := (0 : ℝ))).isOpen_compl.preimage dotContinuous
  obtain ⟨n, k, hk, sizePositive, projNonzero⟩ :=
    hit U openU (nonzero_projection direction ν.support span nx)
  let b (u : A) := (x ⬝ᵥ direction u)^2
  have nonneg (m : ℕ) : 0 ≤ qform x (matrixPiece direction m η) := by
    rw [qform_piece]
    exact stratumSum_nonneg (observable_nonneg (fun u => sq_nonneg (x ⬝ᵥ direction u))) m η
  refine (summable_qform direction η entries x).tsum_pos nonneg n ?_
  rw [qform_piece, stratumSum, FiniteMarkedPoisson.markedSum]
  change 0 < ∑ j ∈ Finset.range (η n).1, observable b ((η n).2 j)
  have positive : 0 < observable b ((η n).2 k) :=
    mul_pos (sq_pos_of_ne_zero projNonzero) sizePositive
  exact positive.trans_le
    (Finset.single_le_sum (fun j _ => observable_nonneg (fun u => sq_nonneg (x ⬝ᵥ direction u)) _)
      (Finset.mem_range.mpr hk))

/-- Euclidean unit directions in real coordinates, given by the
usual sum-of-squares equation rather than the max-norm sphere. -/
abbrev UnitDirections (ι : Type*) [Fintype ι] := {u : ι → ℝ // ∑ i, u i ^ 2 = 1}

instance [Nonempty ι] : Nonempty (UnitDirections ι) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨⟨fun j : ι => if j = i then 1 else 0, ?_⟩⟩
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · exact fun h => (h (Finset.mem_univ i)).elim

theorem unitDirection_bounded (u : UnitDirections ι) (i : ι) : |u.val i| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  calc
    _ ≤ ∑ j, u.val j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (u.val j)) (Finset.mem_univ i)
    _ = 1 := u.property

/-- Exact unit-sphere specialization: the same constructed random
matrix is positive definite almost surely and satisfies (1). -/
theorem unit_sphere_stable_matrix [Nonempty ι]
    (ν : Measure (UnitDirections ι)) [IsFiniteMeasure ν] {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1)
    (span : Submodule.span ℝ (Subtype.val '' ν.support) = ⊤) :
    (∀ᵐ η ∂markedCloud ν α, (matrixSum Subtype.val η).PosDef) ∧
      (∀ x : ι → ℝ,
        (∫ η, Real.exp (-(x ⬝ᵥ ((matrixSum Subtype.val η) *ᵥ x))) ∂markedCloud ν α) =
        Real.exp (-(∫ u, |x ⬝ᵥ u.val| ^ (2 * α) ∂ν))) := by
  have continuousCoordinate (i : ι) : Continuous (fun u : UnitDirections ι => u.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  exact ⟨matrix_posDef_ae ν hα hα₁ Subtype.val continuousCoordinate unitDirection_bounded span,
    fun x => matrix_laplace_eq_one ν hα hα₁ Subtype.val
      (fun i => (continuousCoordinate i).measurable) unitDirection_bounded x⟩

end KiwiLean.R192.StableMatrixPositive

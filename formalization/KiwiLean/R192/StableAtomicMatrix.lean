import KiwiLean.R192.StableAtomicTilt
import KiwiLean.R192.GaussianQuadraticIntegral
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # Actual quadratic form and positive definiteness for atomic stable weights -/

namespace KiwiLean.R192.StableAtomicMatrix

open Matrix MeasureTheory
open KiwiLean.R192.AtomicDeterminantIntegration KiwiLean.R192.PositiveStableLaw
  KiwiLean.R192.GaussianQuadraticIntegral
open scoped BigOperators NNReal InnerProductSpace
noncomputable section
variable {ι : Type*} [Fintype ι] {n : ℕ}

def atomicMatrix (a : ι → EuclideanSpace ℝ (Fin n)) (s : ι → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  weightedAtoms (fun i j => (WithLp.ofLp (a j)) i) s

theorem atomicMatrix_eq_rankOneSum (a : ι → EuclideanSpace ℝ (Fin n)) (s : ι → ℝ) :
    atomicMatrix a s = ∑ i, s i • vecMulVec (WithLp.ofLp (a i)) (WithLp.ofLp (a i)) := by
  apply Matrix.ext
  intro i j
  simp only [atomicMatrix, weightedAtoms, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul]

private theorem rankOne_mulVec (u y : Fin n → ℝ) :
    vecMulVec u u *ᵥ y = (u ⬝ᵥ y) • u := by
  rw [Matrix.vecMulVec_mulVec]
  ext j
  exact mul_comm _ _

theorem atomicMatrix_dot (a : ι → EuclideanSpace ℝ (Fin n)) (s : ι → ℝ) (y : Fin n → ℝ) :
    y ⬝ᵥ (atomicMatrix a s *ᵥ y) = ∑ i, s i * ((WithLp.ofLp (a i)) ⬝ᵥ y) ^ 2 := by
  rw [atomicMatrix_eq_rankOneSum, Matrix.sum_mulVec, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mulVec, rankOne_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, dotProduct_comm y (WithLp.ofLp (a i)), pow_two]

theorem atomicMatrix_quadratic (a : ι → EuclideanSpace ℝ (Fin n)) (s : ι → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadratic (atomicMatrix a s) x = ∑ i, s i * ⟪a i, x⟫_ℝ ^ 2 := by
  rw [quadratic_eq_dot, atomicMatrix_dot]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private theorem nonzero_pairing {v : ι → (Fin n → ℝ)}
    (span : Submodule.span ℝ (Set.range v) = ⊤) {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ i, x ⬝ᵥ v i ≠ 0 := by
  classical
  by_contra! failure
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => x ⬝ᵥ y, map_add' := dotProduct_add x
      map_smul' := fun c y => dotProduct_smul c x y }
  have ho : Submodule.span ℝ (Set.range v) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr (failure i)
  have hm : x ∈ L.ker := ho (span ▸ Submodule.mem_top)
  exact hx (dotProduct_self_eq_zero.mp (LinearMap.mem_ker.mp hm))

theorem atomicMatrix_posDef (a : ι → EuclideanSpace ℝ (Fin n)) (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (span : Submodule.span ℝ (Set.range fun i => WithLp.ofLp (a i)) = ⊤) :
    (atomicMatrix a s).PosDef := by
  have hpos : (atomicMatrix a s).PosSemidef := by
    rw [atomicMatrix_eq_rankOneSum]
    apply posSemidef_sum
    intro i _
    have h : (vecMulVec (WithLp.ofLp (a i)) (WithLp.ofLp (a i))).PosSemidef := by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star (WithLp.ofLp (a i))
    exact h.smul (hs i).le
  refine PosDef.of_dotProduct_mulVec_pos hpos.isHermitian ?_
  intro y hy
  rw [star_trivial, atomicMatrix_dot]
  obtain ⟨i, hi⟩ := nonzero_pairing span hy
  have hn : (WithLp.ofLp (a i)) ⬝ᵥ y ≠ 0 := by rw [dotProduct_comm]; exact hi
  exact (mul_pos (hs i) (sq_pos_of_ne_zero hn)).trans_le
    (Finset.single_le_sum (fun j _ => mul_nonneg (hs j).le (sq_nonneg ((WithLp.ofLp (a j)) ⬝ᵥ y)))
      (Finset.mem_univ i))

theorem stable_atomic_aepos {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∀ᵐ s : ι → ℝ ∂Measure.pi (fun _ => stableLaw α), ∀ i, 0 < s i :=
  ae_all_iff.mpr (fun i => ((measurePreserving_eval (fun _ : ι => stableLaw α) i).quasiMeasurePreserving).ae (stableLaw_positive hα hα₁))

theorem measurable_atomicMatrix (a : ι → EuclideanSpace ℝ (Fin n)) : Measurable (atomicMatrix a) := by
  apply Measurable.of_eval_matrix
  intro i j
  change Measurable (fun s : ι → ℝ =>
    ∑ k, s k * ((WithLp.ofLp (a k)) i * (WithLp.ofLp (a k)) j))
  exact Finset.measurable_sum _ (fun k _ => (measurable_pi_apply k).mul_const _)

end
end KiwiLean.R192.StableAtomicMatrix

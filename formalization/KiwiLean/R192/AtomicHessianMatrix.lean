module

public import KiwiLean.R192.AtomicGaugeDerivatives
public import KiwiLean.R192.GaussianQuadraticIntegral
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-! # The Hessian is the actual positive weighted rank-one matrix on each chamber -/

namespace KiwiLean.R192.AtomicHessianMatrix

open Matrix AtomicGaugeDerivatives
open scoped InnerProductSpace BigOperators
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι]

abbrev Coord (n : ℕ) := Fin n → ℝ

def coefficient (p : ℝ) (a : ι → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (i : ι) : ℝ :=
  p * (p - 1) * |⟪a i, x⟫_ℝ| ^ (p - 2)

def hessianMatrix (p : ℝ) (a : ι → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i, coefficient p a x i • vecMulVec (WithLp.ofLp (a i)) (WithLp.ofLp (a i))

private theorem rankOne_mulVec_eq (u y : Coord n) :
    vecMulVec u u *ᵥ y = (u ⬝ᵥ y) • u := by
  rw [Matrix.vecMulVec_mulVec]
  ext j
  exact mul_comm _ _

theorem hessianMatrix_mulVec (p : ℝ) (a : ι → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix p a x *ᵥ WithLp.ofLp y = WithLp.ofLp (hessian p a x y) := by
  rw [hessian_apply, WithLp.ofLp_sum, hessianMatrix, Matrix.sum_mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mulVec, rankOne_mulVec_eq, WithLp.ofLp_smul]
  simp only [coefficient, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, smul_smul]
  rw [dotProduct_comm (WithLp.ofLp (a i)) (WithLp.ofLp y)]

private theorem exists_nonzero_pairing (v : ι → Coord n)
    (span : Submodule.span ℝ (Set.range v) = ⊤) {y : Coord n} (hy : y ≠ 0) :
    ∃ i, y ⬝ᵥ v i ≠ 0 := by
  classical
  by_contra! failure
  let L : Coord n →ₗ[ℝ] ℝ :=
    { toFun := fun z => y ⬝ᵥ z
      map_add' := dotProduct_add y
      map_smul' := fun c z => dotProduct_smul c y z }
  have le : Submodule.span ℝ (Set.range v) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro z ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr (failure i)
  have own : y ∈ L.ker := le (span ▸ Submodule.mem_top)
  exact hy (dotProduct_self_eq_zero.mp (LinearMap.mem_ker.mp own))

theorem hessianMatrix_posDef {p : ℝ} (hp : 1 < p)
    (a : ι → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (regular : ∀ i, ⟪a i, x⟫_ℝ ≠ 0)
    (span : Submodule.span ℝ (Set.range fun i => WithLp.ofLp (a i)) = ⊤) :
    (hessianMatrix p a x).PosDef := by
  have hc (i : ι) : 0 < coefficient p a x i :=
    mul_pos (mul_pos (zero_lt_one.trans hp) (sub_pos.mpr hp))
      (Real.rpow_pos_of_pos (abs_pos.mpr (regular i)) _)
  have hm (i : ι) : (vecMulVec (WithLp.ofLp (a i)) (WithLp.ofLp (a i))).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (WithLp.ofLp (a i))
  have hd : (hessianMatrix p a x).PosSemidef :=
    posSemidef_sum _ (fun i _ => (hm i).smul (hc i).le)
  refine PosDef.of_dotProduct_mulVec_pos hd.isHermitian ?_
  intro y hy
  rw [star_trivial, hessianMatrix, Matrix.sum_mulVec, dotProduct_sum]
  simp_rw [Matrix.smul_mulVec, rankOne_mulVec_eq, dotProduct_smul, smul_eq_mul, ← mul_assoc]
  obtain ⟨i, hi⟩ := exists_nonzero_pairing (fun i => WithLp.ofLp (a i)) span hy
  have nonnegative (j : ι) : 0 ≤
      coefficient p a x j * (WithLp.ofLp (a j) ⬝ᵥ y) * (y ⬝ᵥ WithLp.ofLp (a j)) := by
    rw [dotProduct_comm (WithLp.ofLp (a j)) y, mul_assoc, ← pow_two]
    exact mul_nonneg (hc j).le (sq_nonneg _)
  have positive : 0 <
      coefficient p a x i * (WithLp.ofLp (a i) ⬝ᵥ y) * (y ⬝ᵥ WithLp.ofLp (a i)) := by
    rw [dotProduct_comm (WithLp.ofLp (a i)) y, mul_assoc, ← pow_two]
    exact mul_pos (hc i) (sq_pos_of_ne_zero hi)
  exact positive.trans_le (Finset.single_le_sum (fun j _ => nonnegative j) (Finset.mem_univ i))

end
end KiwiLean.R192.AtomicHessianMatrix

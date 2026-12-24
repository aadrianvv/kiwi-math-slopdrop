import KiwiLean.S0001.MeetingSemigroup
import Mathlib.Tactic.Abel

open scoped BigOperators Matrix Matrix.Norms.Operator
open Matrix NormedSpace

namespace KiwiLean.S0001

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exponential of a scalar multiple of an idempotent projection. -/
theorem exp_smul_proj (J : Matrix ι ι ℝ) (c : ℝ) (hJ : J*J = J) :
    NormedSpace.exp (c • J) = 1 + (Real.exp c - 1) • J := by
  have h1 : SemiconjBy J (c • J) (c • (1 : Matrix ι ι ℝ)) := by
    change J * (c • J) = (c • (1 : Matrix ι ι ℝ)) * J
    rw [mul_smul_comm, smul_mul_assoc, hJ, one_mul]
  have he1 := h1.exp_right
  change J * NormedSpace.exp (c • J) = NormedSpace.exp (c • (1 : Matrix ι ι ℝ)) * J at he1
  have hscalar : NormedSpace.exp (c • (1 : Matrix ι ι ℝ)) = Real.exp c • 1 := by
    have h := algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := Matrix ι ι ℝ) c
    rw [← Real.exp_eq_exp_ℝ] at h
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
    exact h.symm
  rw [hscalar, smul_mul_assoc, one_mul] at he1
  have h2 : SemiconjBy (1 - J) (c • J) (0 : Matrix ι ι ℝ) := by
    change (1 - J) * (c • J) = 0 * (1 - J)
    rw [mul_smul_comm, sub_mul, one_mul, hJ, sub_self, smul_zero, zero_mul]
  have he2 := h2.exp_right
  change (1 - J) * NormedSpace.exp (c • J) = NormedSpace.exp (0 : Matrix ι ι ℝ) * (1 - J) at he2
  rw [exp_zero, one_mul] at he2
  calc
    _ = J * NormedSpace.exp (c • J) + (1-J) * NormedSpace.exp (c • J) := by
      rw [← add_mul]
      have he : J+(1-J)=1 := by abel
      rw [he,one_mul]
    _ = Real.exp c • J + (1-J) := by rw [he1,he2]
    _ = _ := by rw [sub_smul, one_smul]; abel

theorem heat_mul_proj (D J : Matrix ι ι ℝ) (t : ℝ) (hDJ : D*J=0) :
    heat D t * J = J := by
  have h : SemiconjBy J (0 : Matrix ι ι ℝ) (t • (-D)) := by
    change J*0=(t • (-D))*J
    rw [mul_zero, smul_mul_assoc, neg_mul, hDJ, neg_zero, smul_zero]
  have h' := h.exp_right
  change J * NormedSpace.exp (0 : Matrix ι ι ℝ) = heat D t * J at h'
  rwa [exp_zero, mul_one, eq_comm] at h'

theorem proj_mul_heat (D J : Matrix ι ι ℝ) (t : ℝ) (hJD : J*D=0) :
    J * heat D t = J := by
  have h : SemiconjBy J (t • (-D)) (0 : Matrix ι ι ℝ) := by
    change J*(t • (-D))=0*J
    rw [mul_smul_comm, mul_neg, hJD, neg_zero, smul_zero, zero_mul]
  have h' := h.exp_right
  change J * heat D t = NormedSpace.exp (0 : Matrix ι ι ℝ) * J at h'
  rwa [exp_zero, one_mul] at h'

/-- Adding the stationary projection to the generator only changes its
    constant component, whose scalar exponential is explicit. -/
theorem heat_shift (D J : Matrix ι ι ℝ) (t : ℝ)
    (hJ : J*J=J) (hDJ : D*J=0) (hJD : J*D=0) :
    heat (D+J) t = heat D t + (Real.exp (-t)-1) • J := by
  have hcomm : Commute D J := show D*J=J*D by rw [hDJ,hJD]
  have hcomm' : Commute (t • (-D)) (t • (-J)) := (hcomm.neg_left.neg_right.smul_left t).smul_right t
  rw [heat, neg_add, smul_add, Matrix.exp_add_of_commute _ _ hcomm']
  change heat D t * NormedSpace.exp (t • (-J)) = _
  rw [smul_neg, ← neg_smul, exp_smul_proj J (-t) hJ, mul_add, mul_one, mul_smul_comm,
    heat_mul_proj D J t hDJ]

/-- The Gram matrix changes by the scalar exponential squared on the
    stationary projection; no mean-zero basis construction is needed. -/
theorem heatGram_shift (D J : Matrix ι ι ℝ) (t : ℝ)
    (hJ : J*J=J) (hJs : Jᵀ=J) (hDJ : D*J=0) (hJD : J*D=0) :
    heatGram (D+J) t = heatGram D t + (Real.exp (-2*t)-1) • J := by
  have hP : heat D t * J = J := heat_mul_proj D J t hDJ
  have hPT : J * (heat D t)ᵀ = J := by
    have h := congrArg transpose hP
    rwa [transpose_mul, hJs] at h
  simp only [heatGram]
  rw [heat_transpose (D+J), heat_transpose D, heat_shift D J t hJ hDJ hJD,
    transpose_add, transpose_smul, hJs]
  let c := Real.exp (-t)-1
  change (heat D t + c • J) * ((heat D t)ᵀ + c • J) =
      heat D t * (heat D t)ᵀ + (Real.exp (-2*t)-1) • J
  rw [mul_add, add_mul, add_mul, smul_mul_assoc, hPT, mul_smul_comm, hP,
    smul_mul_assoc, mul_smul_comm, hJ, smul_smul]
  have hc : c + c + c*c = Real.exp (-2*t)-1 := by
    dsimp [c]
    have heq : -2*t = -t + -t := by ring
    rw [heq, Real.exp_add]
    ring
  rw [← hc, add_smul, add_smul]
  abel

end KiwiLean.S0001

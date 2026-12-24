import KiwiLean.S0001.SetSeries
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

open scoped BigOperators Matrix Matrix.Norms.Operator Topology
open Matrix NormedSpace
namespace KiwiLean.S0001.UniformizedSemigroup
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The killed stochastic matrix, with rows zero on the target set. -/
def killedMatrix (P : V → V → ℝ) (B : Finset V) : Matrix V V ℝ :=
  fun x z => if x ∈ B then 0 else P x z

lemma killedMatrix_mulVec (P : V → V → ℝ) (B : Finset V) (f : V → ℝ) :
    killedMatrix P B *ᵥ f = SetSeries.step P B f := by
  ext x; by_cases hx : x ∈ B <;> simp [killedMatrix, SetSeries.step_apply, Matrix.mulVec, dotProduct, hx]

lemma killedMatrix_pow_mulVec (P : V → V → ℝ) (B : Finset V) (f : V → ℝ) (n : ℕ) :
    (killedMatrix P B ^ n) *ᵥ f = HittingSeries.evolve (SetSeries.step P B) n f := by
  induction n with
  | zero => simp [HittingSeries.evolve]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, killedMatrix_mulVec]
    rfl

lemma exp_scalar_id (t : ℝ) : NormedSpace.exp (t • (1 : Matrix V V ℝ)) = Real.exp t • 1 := by
  have h : (t • (1 : Matrix V V ℝ)) = Matrix.diagonal (fun _ : V => t) := by
    ext x y; by_cases hxy : x = y <;> simp [hxy]
  have he : (Real.exp t • (1 : Matrix V V ℝ)) = Matrix.diagonal (fun _ : V => Real.exp t) := by
    ext x y; by_cases hxy : x = y <;> simp [hxy]
  rw [h, Matrix.exp_diagonal, he]
  simp [Real.exp_eq_exp_ℝ]

/-- The exponential of the killed uniformization generator is exactly the
Poisson mixture of powers, not a surrogate kernel with assumed properties. -/
theorem exp_poisson (K : Matrix V V ℝ) (s : ℝ) :
    HasSum (fun n : ℕ => (Real.exp (-s) * s ^ n / n.factorial) • K ^ n)
      (NormedSpace.exp (s • (K - 1))) := by
  have he : s • (K - 1) = s • K + (-s) • (1 : Matrix V V ℝ) := by simp [sub_eq_add_neg]
  have hc : Commute (s • K) ((-s) • (1 : Matrix V V ℝ)) :=
    ((Commute.one_right K).smul_left s).smul_right (-s)
  rw [he, Matrix.exp_add_of_commute _ _ hc, exp_scalar_id]
  have hprod : NormedSpace.exp (s • K) * (Real.exp (-s) • (1 : Matrix V V ℝ)) =
      Real.exp (-s) • NormedSpace.exp (s • K) := by simp
  rw [hprod]
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • K)).const_smul (Real.exp (-s))
  have hh : (fun n : ℕ => (Real.exp (-s) * s ^ n / n.factorial) • K ^ n) =
      (fun n : ℕ => Real.exp (-s) • ((n.factorial : ℝ)⁻¹ • (s • K)^n)) := by
    funext n
    rw [smul_pow, smul_smul, smul_smul]
    congr 1
    ring
  rw [hh]
  exact hs

end
end KiwiLean.S0001.UniformizedSemigroup

#print axioms KiwiLean.S0001.UniformizedSemigroup.exp_poisson

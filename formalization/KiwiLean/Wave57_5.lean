import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! MO 468413, the three assertions about f and h. The finite counterexamples
are credited to prior open-math-agents work in the source audit. -/
namespace KiwiLean.Wave57_5
open Polynomial Finset

def A (t d k : ℕ) : ℤ :=
  ∑ j ∈ range (k+1), (-1 : ℤ)^(k-j) * k.choose j * (j.choose t).choose d

/-- Newton expansion, for every argument, of the nested binomial in the question. -/
theorem newton (t d n : ℕ) :
    (((n.choose t).choose d : ℕ) : ℤ) =
      ∑ k ∈ range (n+1), (n.choose k : ℤ) * A t d k := by
  simpa [fwdDiff_iter_eq_sum_shift,A,nsmul_eq_mul,zsmul_eq_mul] using
    shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun j : ℕ => ((j.choose t).choose d : ℤ)) n 0

noncomputable def f (t d : ℕ) : ℤ[X] :=
  ∑ k ∈ range (t*d+1), C (A t d k) * X^(t*d-k)

noncomputable def h (t d : ℕ) := (f t d).comp (X-1)

private theorem coeffShift (t d j : ℕ) : (h t d).coeff j =
    ∑ k ∈ range (t*d+1), A t d k * ((-1 : ℤ)^(t*d-k-j) * (t*d-k).choose j) := by
  simp only [h,f,Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp,finsetSum_coeff,coeff_C_mul]
  simp only [sub_eq_add_neg, ← C_1, ← map_neg, coeff_X_add_C_pow]

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- The shifted polynomial at (3,8) violates the first log-concavity inequality
and has different nonzero endpoint coefficients at degrees 0 and 19. -/
theorem shifted_counterexample :
    let H := h 3 8
    H.coeff 1 ^ 2 < H.coeff 0 * H.coeff 2 ∧
    H.coeff 0 = 1 ∧ H.coeff 19 = 45 ∧ (∀ j, 19 < j → H.coeff j = 0) := by
  dsimp only
  have vals : (h 3 8).coeff 0 = 1 ∧ (h 3 8).coeff 1 = 140 ∧
      (h 3 8).coeff 2 = 20485 ∧ (h 3 8).coeff 19 = 45 := by
    simp only [coeffShift,A,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  refine ⟨by rw [vals.1,vals.2.1,vals.2.2.1]; decide,vals.1,vals.2.2.2,?_⟩
  intro j hj
  rw [coeffShift]
  apply sum_eq_zero
  intro k _
  by_cases hk : k < 5
  · have hz : ∀ k : Fin 5, A 3 8 k = 0 := by decide +kernel
    rw [show A 3 8 k = 0 from hz ⟨k,hk⟩,zero_mul]
  · rw [Nat.choose_eq_zero_of_lt (show 3*8-k < j by omega)]
    simp

private theorem even_formula : f 4 2 = (X+1)*(10*X^2+35*X+35) := by
  have values : ∀ k : Fin 9, A 4 2 k =
      (if k.val = 5 then 10 else if k.val = 6 then 45 else if k.val = 7 then 70 else
       if k.val = 8 then 35 else 0) := by
    simp only [A,Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  unfold f
  norm_num [sum_range_succ,show ∀ k (hk : k < 9), A 4 2 k =
    (if k = 5 then 10 else if k = 6 then 45 else if k = 7 then 70 else
      if k = 8 then 35 else 0) from fun k hk => values ⟨k,hk⟩]; ring

/-- The even-t polynomial has a root with nonzero imaginary part. -/
theorem even_nonreal_root : ∃ z : ℂ, z.im ≠ 0 ∧ (f 4 2).eval₂ (Int.castRingHom ℂ) z = 0 := by
  let z : ℂ := ⟨-7/4,Real.sqrt 7 / 4⟩
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  refine ⟨z,by change Real.sqrt 7 / 4 ≠ 0; positivity,?_⟩
  rw [even_formula,eval₂_mul]
  apply mul_eq_zero_of_right
  apply Complex.ext <;>
    norm_num [z,eval₂_add,eval₂_mul,eval₂_pow,Complex.mul_re,Complex.mul_im,pow_two] <;>
    nlinarith

#print axioms newton
#print axioms shifted_counterexample
#print axioms even_nonreal_root

end KiwiLean.Wave57_5

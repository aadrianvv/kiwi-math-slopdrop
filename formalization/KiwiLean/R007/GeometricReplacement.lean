import KiwiLean.R007.GeometricLetters
import KiwiLean.R033.CltArray
/-! Finite distribution-level normal comparison for each unrounded or
rounded wing: no identical laws, no symmetry, no Fourier inversion. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Real Finset KiwiLean.R033

def normalLetter (p:unitInterval) (w:ℝ):Measure ℝ:=gaussianReal 0 (letterVariance p w)
instance (p:unitInterval) (w:ℝ):IsProbabilityMeasure (normalLetter p w):=by
  unfold normalLetter;infer_instance

theorem geometric_array_price (p:ℕ→unitInterval) (hp:∀i,p i≠0) (w:ℕ→ℝ) (n:ℕ) (u v:ℝ):
    |stepAvg (arraySumLaw (fun i=>letterLaw (p i) (w i)) n) u v -
      stepAvg (arraySumLaw (fun i=>normalLetter (p i) (w i)) n) u v| ≤
      ((4/3:ℝ)*|v|^3)*∑i∈range n,(|w i|^3*(7/(p i:ℝ)^3)+
        (√(letterVariance (p i) (w i):ℝ))^3*(∫z,|z|^3 ∂gaussianReal 0 1)) := by
  let l i:=letterLaw (p i) (w i)
  let g i:=normalLetter (p i) (w i)
  have hi i:=letter_moments (p i) (hp i) (w i)
  have hj i:=normal_letter_moments (letterVariance (p i) (w i))
  refine (triangular_lindeberg l g v (fun i=>(hi i).1) (fun i=>(hi i).2.1) (fun i=>(hi i).2.2.1)
    (fun i=>(hj i).1) (fun i=>(hj i).2.1) (fun i=>(hj i).2.2.1)
    (fun i=>(hi i).2.2.2.1.trans (hj i).2.2.2.1.symm)
    (fun i=>(hi i).2.2.2.2.1.trans (hj i).2.2.2.2.symm) n u).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum;intro i _
  exact add_le_add (hi i).2.2.2.2.2 (normal_letter_price _).le

theorem gaussian_array_total (w:ℕ→NNReal) (n:ℕ):
    arraySumLaw (fun i=>gaussianReal 0 (w i)) n=gaussianReal 0 (∑i∈range n,w i):=by
  induction n with
  | zero=>simp [arraySumLaw]
  | succ n ih=>
    rw [arraySumLaw,ih,gaussianReal_conv_gaussianReal,sum_range_succ,zero_add,add_comm (w n)]

#print axioms geometric_array_price
#print axioms gaussian_array_total
end KiwiLean.R007.BlockFourier

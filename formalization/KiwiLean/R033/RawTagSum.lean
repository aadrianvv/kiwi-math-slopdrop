import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
/-! A single shared charge on the three sorts of physical end tags. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset Real
def rawTagProfile {N:ℕ}(b:Bool)(p:Fin N→ℝ)(A:ℝ):Option (Fin N⊕Fin N)→ℝ
  | none=>A
  | some (.inl j)=>if b then A else p j
  | some (.inr j)=>if b then p j else A

theorem raw_tag_sum {N:ℕ}(e:Option (Fin N⊕Fin N)→ℝ)(b:Bool)(p:Fin N→ℝ)(A:ℝ)
    (ep:∀j,0≤e j)(pp:∀j,0≤p j)(ap:0≤A):
    (∑j:Fin N,sqrt 2*e (some (if b then .inr j else .inl j))*p j)+sqrt 2*e none*A+
    (∑j:Fin N,2*sqrt 2*e (some (if b then .inl j else .inr j))*A)≤
    ∑j:Option (Fin N⊕Fin N),3*e j*rawTagProfile b p A j:=by
  have sq:2*sqrt 2≤3:=by nlinarith only [Real.sq_sqrt (by norm_num:(0:ℝ)≤2),Real.sqrt_nonneg 2]
  have s3:sqrt 2≤3:=by linarith only [sq,Real.sqrt_nonneg 2]
  have one (j:Option (Fin N⊕Fin N))(x:ℝ)(hx:0≤x):sqrt 2*e j*x≤3*e j*x:=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s3 (ep j)) hx
  have two (j:Option (Fin N⊕Fin N)):2*sqrt 2*e j*A≤3*e j*A:=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sq (ep j)) ap
  have s (q:Fin N→Option (Fin N⊕Fin N)):=sum_le_sum (s:=univ) (fun (j:Fin N) _=>one (q j) (p j) (pp j))
  have v (q:Fin N→Option (Fin N⊕Fin N)):=sum_le_sum (s:=univ) (fun (j:Fin N) _=>two (q j))
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  cases b <;>simp only [rawTagProfile,Bool.false_eq_true,ite_true,ite_false]
  · have H:=add_le_add (add_le_add (s (fun j=>some (Sum.inl j))) (one none A ap)) (v (fun j=>some (Sum.inr j)))
    linarith only [H]
  · have H:=add_le_add (add_le_add (s (fun j=>some (Sum.inr j))) (one none A ap)) (v (fun j=>some (Sum.inl j)))
    linarith only [H]
#print axioms raw_tag_sum
end KiwiLean.R033

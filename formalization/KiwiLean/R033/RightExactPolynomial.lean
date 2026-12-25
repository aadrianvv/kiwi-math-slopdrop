import KiwiLean.R033.PhysicalRightFrequency
import KiwiLean.R033.ThreePieceRead
/-! Unnormalized compact-frequency comparison with the actual polynomial.
Testing the opposite end reverses the printed degree and the reciprocal
weights, not the signs (because the printed degree is even). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

def rightFinite (n:ℕ)(v:ℕ→ℝ)(s:ℝ)(rev:Bool)(w R:ℝ):ℝ:=
  ∑j∈range (n+1),rightWeight rev w R ((n:ℝ)+4) ((j:ℝ)+2)*(s^j*v j)
theorem rightWeight_reflect (rev:Bool)(w R J y:ℝ):
    rightWeight rev w R J (J-y)=rightWeight (!rev) w R J y:=by
  cases rev <;>simp only [rightWeight,rightSlope,rightOffset,Bool.not_false,Bool.not_true,
     Bool.false_eq_true,ite_true,ite_false,zero_add] <;>congr 1 <;>ring
theorem right_forward_actual (n:ℕ)(v:ℕ→ℝ)(s w R:ℝ):
    rightFinite n v s false w R=exp (-(w/R)*2)*(kac (n+1) v).eval (s*exp (-(w/R))):=by
  rw [rightFinite,kac_eval,mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [rightWeight,rightOffset,rightSlope,Bool.false_eq_true,ite_false,zero_add,mul_pow,←Real.exp_nat_mul]
  rw [show -(w/R)*((j:ℝ)+2)=-(w/R)*2+j*(-(w/R)) by ring,Real.exp_add]
  ring

theorem right_reverse_is_forward {n:ℕ}(hn:Even n)(v:ℕ→ℝ){s:ℝ}(hs:s^2=1)(w R:ℝ):
    rightFinite n v s true w R=rightFinite n (fun j=>v (n-j)) s false w R:=by
  let f:=fun j:ℕ=>rightWeight false w R ((n:ℝ)+4) ((j:ℝ)+2)*(s^j*v (n-j))
  change _=∑j∈range (n+1),f j
  rw [←Finset.sum_range_reflect f (n+1)]
  unfold rightFinite
  apply Finset.sum_congr rfl
  intro j hj
  have jn:j≤n:=by have:=Finset.mem_range.mp hj;omega
  have val:n+1-1-j=n-j:=by omega
  dsimp only [f]
  simp only [val,even_reverse_power hn jn hs,show n-(n-j)=j by omega,pulse_shifted_reversal jn,
     rightWeight_reflect,Bool.not_false]
theorem right_finite_actual {n:ℕ}(hn:Even n)(v:ℕ→ℝ){s:ℝ}(hs:s^2=1)(rev:Bool)(w R:ℝ):
    rightFinite n v s rev w R=exp (-(w/R)*2)*(kac (n+1) (if rev then fun j=>v (n-j) else v)).eval
      (s*exp (-(w/R))):=by
  cases rev with
  | false=>exact right_forward_actual n v s w R
  | true=>exact (right_reverse_is_forward hn v hs w R).trans (right_forward_actual n _ s w R)

theorem right_three_piece {n H:ℕ}(hn:Even n)(cut:2*H≤n)(L U M:ℕ→ℝ){s:ℝ}(hs:s^2=1)(rev:Bool)(w R:ℝ):
    let J:ℝ:=(n:ℝ)+4
    rightFinite n (threePiece n H L U M) s rev w R=
      (∑j∈range H,rightWeight rev w R J ((j:ℝ)+2)*(s^j*L j))+
      (∑j∈Finset.Icc H (n-H),rightWeight rev w R J ((j:ℝ)+2)*(s^j*M j))+
      (∑j∈range H,rightWeight (!rev) w R J ((j:ℝ)+2)*(s^j*U j)):=by
  dsimp only
  let J:ℝ:=(n:ℝ)+4
  let f:=fun j:ℕ=>rightWeight rev w R J ((j:ℝ)+2)*s^j
  have B:=three_piece_sum n H cut L U M f
  have K(j:ℕ)(hj:j∈range H): f (n-j)=rightWeight (!rev) w R J ((j:ℝ)+2)*s^j:=by
    have le:j≤n:=by have:=Finset.mem_range.mp hj;omega
    simp only [f,pulse_shifted_reversal le,even_reverse_power hn le hs,J,rightWeight_reflect]
  calc _ = ∑j∈range (n+1),f j*threePiece n H L U M j:=by
              unfold rightFinite;apply Finset.sum_congr rfl;intro j _;exact (mul_assoc ..).symm
       _ = _ :=B
       _ = _ :=by
            congr 1
            · congr 1 <;>apply Finset.sum_congr rfl <;>intro j _ <;>exact mul_assoc ..
            · apply Finset.sum_congr rfl;intro j hj;rw [K j hj,mul_assoc]
#print axioms right_finite_actual
#print axioms right_three_piece
end KiwiLean.R033

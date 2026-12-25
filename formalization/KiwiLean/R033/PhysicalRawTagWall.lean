import KiwiLean.R033.PhysicalTagData
import KiwiLean.R033.RawTagSum
import KiwiLean.R033.TruePolynomialBarrier
/-! One shared tuple of marks indexes all four physical Gaussian
readouts: one tag for each end block and just ONE for the middle,
irrespective of the sign or reciprocal used by a channel. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
theorem true_four_raw_wall (F:FBM.{0} (1/2)){n:ℕ}(hn:Even n)(z:Fin 3→DyadicWorld F)
    (matchP:∀u:Fin 3,∀i,fullPrimitiveMatch F (2^i) (z u i))
    (global:∀x:ℝ,(kac (n+1) (degreeAssembly F n z)).eval x≤0)
    (S:Fin 4→Set ℝ):
    z ∈ coupledFour F (fun i y=>(y i).1) (2*(n/4)) S
      (fun i t=>∑j:KacTag (2*(n/4)),3*originalTagMark F n z j*blockProfile (tagCenter (2*(n/4)) j i) t):=by
  intro i t _
  have B:=true_polynomial_gaussian_barrier F hn z matchP global (readRev i) (readNeg i) t
  dsimp only at B
  apply B.trans
  let h:=2*(n/4)
  let N:=prefixCover h
  let A:=blockProfile (log ((h:ℝ)+2)) t
  let p:=fun j:Fin N=>blockProfile (log (actualStart j.val)) t
  have pos(a:ℝ):0≤blockProfile a t:=by unfold blockProfile;split <;>exact (exp_pos _).le
  have D:=raw_tag_sum (originalTagMark F n z) (readRev i) p A (originalTagMark_nonnegative F n z) (fun j=>pos _) (pos _)
  have E(j:KacTag h):rawTagProfile (readRev i) p A j=blockProfile (tagCenter h j i) t:=by
    cases j with
    | none=>rfl
    | some j=>cases j <;>cases u:readRev i <;> simp only [rawTagProfile,tagCenter,u,Bool.false_eq_true,ite_true,ite_false,A,p]
  simp_rw [E] at D
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  cases u:readRev i <;>simp only [u,Bool.not_false,Bool.not_true] at D ⊢ <;>exact D
#print axioms true_four_raw_wall
end KiwiLean.R033

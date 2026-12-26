import KiwiLean.R033.FourthSum
import KiwiLean.R033.MaximalFourth
/-! An actual finite-group bound for both the group sum and its maximum
over every partial sum, at the exact order needed by the dyadic coupling. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal ProbabilityTheory
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}
theorem iid_group_fourth (ind:iIndepFun a μ) (ma:∀j,Measurable (a j)) (H:∀j,MemLp (a j) 4 μ)
    (center:∀i,μ[a i]=0) (unit:∀i,(∫ω,a i ω^2 ∂μ)=1) {C:ℝ} (four:∀i,(∫ω,a i ω^4 ∂μ)≤C) (n:ℕ):
    (∫ω,(pref (fun j=>a j ω) n)^4 ∂μ)≤(n:ℝ)*C+3*(n:ℝ)^2:=by
  let S:=fun n:ℕ=>∑j∈range n,a j
  have sm(n:ℕ):Measurable (S n):=by
    change Measurable (fun ω=>(∑j∈range n,a j) ω)
    simp only [Finset.sum_apply]
    exact Finset.measurable_sum (range n) (fun j _=>ma j)
  have moments(n:ℕ):MemLp (S n) 4 μ:=memLp_finsetSum' _ (fun j _=>H j)
  have m2(i:ℕ):MemLp (a i) 2 μ:=(H i).mono_exponent (by norm_num)
  have hs(n:ℕ): μ[S n]=0:=by
    change (∫w,(∑j∈range n,a j) w ∂μ)=0
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun j _=>(H j).integrable (by norm_num))]
    simp only [center,Finset.sum_const_zero]
  have sq(n:ℕ):(∫w,S n w^2 ∂μ)=(n:ℝ):=by
    rw [←variance_of_integral_eq_zero (sm n).aemeasurable (hs n)]
    change Var[∑j∈range n,a j;μ]=_
    rw [IndepFun.variance_sum (fun j _=>m2 j) (fun _ _ _ _ hij=>ind.indepFun hij)]
    have var(j:ℕ):Var[a j;μ]=1:=(variance_of_integral_eq_zero (ma j).aemeasurable (center j)).trans (unit j)
    simp [var]
  have bound(n:ℕ):(∫w,S n w^4 ∂μ)≤(n:ℝ)*C+3*(n:ℝ)^2:=by
    induction n with
    | zero=>simp [S]
    | succ n ih=>
      have idp:IndepFun (S n) (a n) μ:=ind.indepFun_finsetSum_of_notMem ma (Finset.notMem_range_self)
      have mom:=independent_fourth_add idp (sm n) (ma n) (moments n) (H n) (hs n) (center n)
      have hsucc(w:Ω):S (n+1) w=S n w+a n w:=by simp [S,sum_range_succ]
      simp_rw [hsucc]
      rw [mom,sq,unit,Nat.cast_succ];nlinarith only [ih,four n]
  simpa only [pref,S,Finset.sum_apply] using bound n

theorem iid_group_max_fourth (ind:iIndepFun a μ) (ma:∀j,Measurable (a j)) (H:∀j,MemLp (a j) 4 μ)
    (center:∀i,μ[a i]=0) (unit:∀i,(∫ω,a i ω^2 ∂μ)=1) {C:ℝ} (four:∀i,(∫ω,a i ω^4 ∂μ)≤C) (n:ℕ):
    (∫ω,(runAbs (fun j=>a j ω) n)^4 ∂μ)≤16*((n:ℝ)*C+3*(n:ℝ)^2):=
  (independent_maximal_L4 ind ma H center n).trans
    (mul_le_mul_of_nonneg_left (iid_group_fourth ind ma H center unit four n) (by norm_num))
#print axioms iid_group_max_fourth
end KiwiLean.R033

import KiwiLean.R033.GoodSiteCount
import KiwiLean.R033.DegreeDrop
/-! In the positive-mean Kac case the wrong-sign contribution is genuinely
negligible, uniformly for the original coefficient law, including atoms.
The quantitative bound in fact requires only pairwise independence and
upper bounds for the individual variances. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal ProbabilityTheory Topology

theorem wrong_sign_drift {Ω:Type*}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (a:ℕ→Ω→ℝ)(L:∀j,MemLp (a j) 2 P)(ind:∀i j,i≠j→IndepFun (a i) (a j) P)
    {m v:ℝ}(mp:0<m)(mean:∀j,m≤P[a j])(var:∀j,Var[a j;P]≤v)
    (n:ℕ)(np:0<n):
    P.real {z|∀x:ℝ,(kac n (fun j=>a j z)).eval x≤0}≤v/((n:ℝ)*m^2):=by
  let S:=∑i∈range n,a i
  have E:(n:ℝ)*m≤P[S]:=by
    change _≤∫z,(∑i∈range n,a i) z ∂P
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _=>(L i).integrable (by norm_num))]
    exact (by simp : (∑_i∈range n,m)=(n:ℝ)*m).ge.trans (Finset.sum_le_sum (fun i _=>mean i))
  have V:Var[S;P]≤(n:ℝ)*v:=by
    change Var[∑i∈range n,a i;P]≤_
    rw [IndepFun.variance_sum (fun i _=>L i) (fun _ _ _ _ hij=>ind _ _ hij)]
    exact (Finset.sum_le_sum (fun i (_:i∈range n)=>var i)).trans_eq (by simp)
  have incl:{z|∀x:ℝ,(kac n (fun j=>a j z)).eval x≤0}⊆{z|(n:ℝ)*m≤|S z-P[S]|}:=by
    intro z h
    have H:=h 1
    simp only [kac_eval,one_pow,mul_one] at H
    have T:S z≤0:=by simpa only [S,Finset.sum_apply] using H
    change (n:ℝ)*m≤|S z-P[S]|
    exact (by linarith only [E,T] : (n:ℝ)*m≤ -(S z-P[S])).trans (neg_le_abs _)
  have n0:0<(n:ℝ):=by exact_mod_cast np
  have z:=ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono incl).trans
    (meas_ge_le_variance_div_sq (memLp_finsetSum' _ (fun i _=>L i)) (mul_pos n0 mp)))
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at z
  apply z.trans ((div_le_div_of_nonneg_right V (sq_nonneg _)).trans_eq ?_)
  field_simp [n0.ne',mp.ne']
#print axioms wrong_sign_drift
end KiwiLean.R033
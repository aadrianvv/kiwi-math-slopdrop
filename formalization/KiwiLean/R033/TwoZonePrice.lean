import KiwiLean.R033.WindowShellFloor
/-! An arbitrary summable sequence of unit-shell displacements on both
ends of a finite Kac window. There is no fixed multiplicative loss:
when the total displacement tends to zero, its relative price tends to one,
uniformly even as the conditioning probability tends to zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal
theorem two_zone_price : ∃L:ℝ,0≤L ∧ ∀{a b:ℝ},0<a→2*a≤b→
    ∀(Q:PathLaw (windowKernel a b)){ι:Type}[Countable ι](t k:ι→ℝ)(s c:ℝ)(e:ℕ→ℝ),
    (∀j,0≤e j)→Summable e→(∀i,a≤exp (t i) ∧ exp (t i)≤b)→(∀i,0≤k i)→
    Q.μ.real {w|∀i,Q.X (t i) w≤k i+e (distanceZone (t i) s)+e (distanceZone (t i) c)}≤
      exp (L*∑'j:ℕ,e j)*Q.μ.real {w|∀i,Q.X (t i) w≤k i}:=by
  obtain ⟨p,hp,p1,W⟩:=window_shell_floor
  let d:ℝ:= -log p
  have d0:0≤d:=neg_nonneg.mpr (log_nonpos hp.le p1)
  refine ⟨2*d,mul_nonneg (by norm_num) d0,?_⟩
  intro a b ha hab Q ι _ t k s c e ep es band kp
  have hpos:=window_cov_nonneg (show a<b by linarith only [ha,hab]) Q
  let A:=exp (d*∑'j:ℕ,e j)
  have step(v:ℝ)(f:ι→ℝ)(fp:∀i,0≤f i):
      Q.μ.real {w|∀i,Q.X (t i) w≤f i+e (distanceZone (t i) v)} ≤
        A*Q.μ.real {w|∀i,Q.X (t i) w≤f i}:=by
    let n:=cutoffZone a b v
    let zone:=fun i=>distanceZone (t i) v
    have bd(i):zone i<n:=zone_below_cutoff ha (by linarith only [ha,hab]) (band i).1 (band i).2 v
    have B:=KiwiLean.R007.Gaussian.finite_block_comparison Q.gaussian Q.meas Q.mean hpos t f zone e n
      (fun i _=>fp i) (fun j _=>ep j) hp p1 (fun j _=>W ha hab Q t v j band)
    simp only [ite_eq_left (bd _)] at B
    apply B.trans
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (fun j (_:j∈range n)=>min_le_left (e j) 1)).trans
      (es.sum_le_tsum _ (fun j _=>ep j))) d0
  have B:=step c (fun i=>k i+e (distanceZone (t i) s)) (fun i=>add_nonneg (kp i) (ep _))
  apply B.trans ((mul_le_mul_of_nonneg_left (step s k kp) (exp_pos _).le).trans_eq ?_)
  rw [←mul_assoc]
  congr 1
  dsimp only [A]
  rw [←exp_add]
  congr 1
  ring
#print axioms two_zone_price
end KiwiLean.R033

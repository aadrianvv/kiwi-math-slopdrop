import KiwiLean.R033.SechUnitPrice
/-! Full finite-window comparison at general barriers with the correct local
standard deviation. In particular handles negative thresholds outside the
cutoff, where replacing the scale by one is invalid. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal Topology ProbabilityTheory

theorem scaled_window_barrier {a b:ℝ}(ab:a<b)(L:PathLaw stationary)(Q:PathLaw (windowKernel a b))
    {ι:Type}[Countable ι](t k:ι→ℝ):
    L.μ.real {z|∀i,windowScale a b (t i)*L.X (t i) z≤k i}≤
        Q.μ.real {z|∀i,Q.X (t i) z≤k i}:=by
  let σ:=windowScale a b
  apply le_of_tendsto_of_tendsto (finite_test_limit (μ:=L.μ) (fun i=>(L.meas _).const_mul (σ (t i))) k)
    (finite_test_limit (μ:=Q.μ) (fun i=>Q.meas (t i)) k)
  apply Eventually.of_forall
  intro S
  let u:=fun j:S=>t j
  have P:=slepian_barrier (L.scaled σ u) (Q.grid u)
    (fun i=>by rw [window_diag _ ab];simp [σ,stationary,sq]) (fun i j=>window_comparison _ _ ab) (fun i:S=>k i)
  rwa [←orthant_law (Measurable.of_eval (fun j:S=>(L.meas _).const_mul (σ (u j)))).aemeasurable,
       ←orthant_law (gaussian_grid Q.gaussian u).aemeasurable] at P

theorem edge_at_clock {a:ℝ}(ap:0<a)(t:ℝ):edge t a=exp (-exp (log a-t)):=by
  rw [sub_eq_add_neg,exp_add,exp_log ap];unfold edge;congr 1;ring

theorem scale_at_most_edge {a b t:ℝ}(ab:a<b):windowScale a b t≤edge t a:=by
  exact (sq_le_sq₀ (scale_pos t ab).le (edge_pos t a).le).1 ((scale_sq t ab).trans_le (sub_le_self _ (sq_nonneg _)))

def clockBandFloor (J L:ℝ):ℝ:=exp (-exp J)*(1-exp (-exp (-L)))
theorem clockBandFloor_pos (J L:ℝ):0<clockBandFloor J L:=
  mul_pos (exp_pos _) (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (exp_pos _))))
theorem scale_near_initial_clock {a b J L t:ℝ}(ap:0<a)(wide:2*a≤b)
    (near:t∈Icc (log a-J) (log a+L)):clockBandFloor J L≤windowScale a b t:=by
  have ab:a<b:=by linarith only [ap,wide]
  have at':exp (-exp J)≤edge t a:=by
    rw [edge_at_clock ap t]
    exact exp_le_exp.mpr (neg_le_neg (exp_le_exp.mpr (by linarith only [near.1])))
  have low:exp (-L)≤exp (-t)*(b-a):=by
    have r:exp (-L)≤exp (log a-t):=exp_le_exp.mpr (by linarith only [near.2])
    rw [sub_eq_add_neg,exp_add,exp_log ap,mul_comm] at r
    exact r.trans (mul_le_mul_of_nonneg_left (by linarith only [wide]) (exp_pos _).le)
  have tail:edge t b=edge t a*exp (-exp (-t)*(b-a)):=by unfold edge;rw [←exp_add];congr 1;ring
  have gap:1-exp (-exp (-L))≤1-exp (-exp (-t)*(b-a)):=by
    apply sub_le_sub_left;apply exp_le_exp.mpr;linarith only [low]
  have d:clockBandFloor J L≤edge t a-edge t b:=by
    rw [tail,←mul_one_sub]
    exact mul_le_mul at' gap (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le))) (edge_pos _ _).le
  apply d.trans
  apply (sq_le_sq₀ (sub_nonneg.mpr (edge_lt t ab).le) (scale_pos t ab).le).1
  rw [scale_sq t ab]
  nlinarith only [mul_nonneg (edge_pos t b).le (sub_nonneg.mpr (edge_lt t ab).le)]
#print axioms scaled_window_barrier
#print axioms scale_near_initial_clock
end KiwiLean.R033

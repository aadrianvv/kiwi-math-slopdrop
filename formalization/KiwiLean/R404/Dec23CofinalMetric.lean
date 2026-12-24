import KiwiLean.R404.MovingParameterLimits
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-! A scalar Cauchy criterion on genuine cofinal spatial or volume cutoffs. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real
open scoped Topology
theorem scalar_limit_of_cofinal_approximations (a:ℕ→ℝ) (err:ℕ→ℝ) (zero:Tendsto err atTop (𝓝 0))
    (near:∀ h:ℕ,0<h→∃ f:ℕ→ℝ,∃ L:ℝ,Tendsto f atTop (𝓝 L) ∧ ∀ᶠ n:ℕ in atTop,|a n-f n|≤err h):
    ∃ L:ℝ,Tendsto a atTop (𝓝 L):=by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  obtain ⟨h,hh,lo⟩:=((zero.eventually (eventually_lt_nhds (show (0:ℝ)<ε/4 by positivity))).and (eventually_gt_atTop 0)).exists
  obtain ⟨f,L,hf,close⟩:=near h lo
  obtain ⟨N,H⟩:=eventually_atTop.mp (close.and (Metric.tendsto_nhds.mp hf (ε/4) (by positivity)))
  refine ⟨N,?_⟩
  intro m hm n hn
  obtain ⟨m1,m2⟩:=H m hm
  obtain ⟨n1,n2⟩:=H n hn
  calc dist (a m) (a n) ≤ dist (a m) (f m)+dist (f m) L+dist L (f n)+dist (f n) (a n):=by
         have e₁:=dist_triangle (a m) (f m) L;have e₂:=dist_triangle L (f n) (a n);have e₃:=dist_triangle (a m) L (a n);linarith
       _ < _:=by rw [dist_comm L (f n),dist_comm (f n) (a n)];rw [←Real.dist_eq] at m1 n1;linarith


theorem common_limit_of_scalar_approximations {a b err:ℕ→ℝ} {y:ℝ}
    (conv:Tendsto a atTop (𝓝 y)) (zero:Tendsto err atTop (𝓝 0))
    (near:∀ h:ℕ,0<h→∃ L:ℝ,(∀ᶠ n:ℕ in atTop,|a n-L|≤err h) ∧ (∀ᶠ n:ℕ in atTop,|b n-L|≤err h)):
    Tendsto b atTop (𝓝 y):=by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨h,hh,hp⟩:=((zero.eventually (eventually_lt_nhds (show (0:ℝ)<ε/4 by positivity))).and (eventually_gt_atTop 0)).exists
  obtain ⟨L,one,two⟩:=near h hp
  filter_upwards [one,two,Metric.tendsto_nhds.mp conv (ε/4) (by positivity)] with n A B close
  rw [←Real.dist_eq] at A B
  exact (dist_triangle (b n) L y).trans_lt (by
    have d:=dist_triangle L (a n) y
    rw [dist_comm L (a n)] at d
    linarith only [A,B,close,hh,d,ep])

#print axioms scalar_limit_of_cofinal_approximations
#print axioms common_limit_of_scalar_approximations
end KiwiLean.R404.Triangular.RecordCross
end

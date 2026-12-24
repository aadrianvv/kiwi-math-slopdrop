import KiwiLean.R033.BilateralCaps
import KiwiLean.R033.GaussianSignMass
import KiwiLean.R033.KacChartGeometry
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory ProbabilityTheory Set Real Filter KiwiLean.P4b.Gauss
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}
theorem gaussian_edge_mass (h:NormalCoeffs a μ):
    ∀ᶠ m:ℕ in atTop, parityMass/4 ≤ lowMass μ a (2*m+1) (edgeSet ((parityMass/16)/((2*m:ℕ)+1))) := by
  let neg:=signedReindex a id (fun _=>-1)
  have hn:NormalCoeffs neg μ:=h.transform Function.injective_id (fun _=>-1) (fun _=>by norm_num)
  have cap:=iid_positive_both_caps hn.indep hn.ident hn.meas (fun i=>(hn.gauss i).memLp_two) hn.centered hn.unitVar
  filter_upwards [cap] with m edge
  apply edge.trans (measureReal_mono ?_)
  intro ω hw x hx
  have q:=hw x hx
  change 0<(kac (2*m+1) (fun j=>(-1)*a j ω)).eval x at q
  change (kac (2*m+1) (fun j=>a j ω)).eval x≤0
  simp only [kac_eval,neg_mul,one_mul,Finset.sum_neg_distrib,neg_pos] at q
  simpa only [kac_eval] using q.le

#print axioms gaussian_edge_mass
end KiwiLean.R033

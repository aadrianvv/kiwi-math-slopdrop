import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic
/-! An original-law square probability estimate upgrades weak convergence
to *setwise* convergence on any fixed finite vector, including events with
atomic boundaries. No $L^∞$ density and no convergence of densities in
total variation are required. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal Topology

theorem setwise_from_square_price {X:Type*}[TopologicalSpace X][MeasurableSpace X]
    [OpensMeasurableSpace X][HasOuterApproxClosed X](ν:Measure X)[IsFiniteMeasure ν][ν.WeaklyRegular]
    {P:ℕ→ProbabilityMeasure X}{μ:ProbabilityMeasure X}(weak:Tendsto P atTop (𝓝 μ))
    {C:ℝ}(cp:0<C)
    (dom:∀G:Set X,MeasurableSet G→∀ᶠ n:ℕ in atTop,((P n:Measure X).real G)^2≤C*ν.real G)
    (E:Set X)(me:MeasurableSet E):
    Tendsto (fun n=>(P n:Measure X).real E) atTop (𝓝 ((μ:Measure X).real E)):=by
  have up(S:Set X)(ms:MeasurableSet S)(δ:ℝ)(dp:0<δ):
      ∀ᶠ n:ℕ in atTop,(P n:Measure X).real S<(μ:Measure X).real S+2*δ:=by
    let a:=δ^2/C
    have ap:0<a:=div_pos (sq_pos_of_pos dp) cp
    obtain ⟨F,sub,fc,sm⟩:=ms.exists_isClosed_sdiff_lt (measure_ne_top ν S) (ENNReal.ofReal_pos.mpr ap).ne'
    have r:ν.real (S \ F)<a:=(ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top ν _)).mp sm
    have mass:(μ:Measure X) F<ENNReal.ofReal ((μ:Measure X).real S+δ):=
      (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top (μ:Measure X) F)).mpr
      (lt_of_le_of_lt (measureReal_mono sub) (lt_add_of_pos_right _ dp))
    have mg:=ProbabilityMeasure.limsup_measure_closed_le_of_tendsto weak fc
    have small:∀ᶠ n in atTop,(P n:Measure X) F<ENNReal.ofReal ((μ:Measure X).real S+δ):=
      eventually_lt_of_limsup_lt (mg.trans_lt mass)
    filter_upwards [dom (S \ F) (ms.diff fc.measurableSet),small] with n hn hf
    have rf:(P n:Measure X).real F<(μ:Measure X).real S+δ:=
      (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hf
    have rhs:C*ν.real (S \ F)<δ^2:=by
      have m:ν.real (S \ F)*C<δ^2:=(lt_div_iff₀ cp).mp r
      linarith only [m]
    have rd:(P n:Measure X).real (S \ F)<δ:=by
      by_contra! h
      exact (not_lt_of_ge (pow_le_pow_left₀ dp.le h 2)) (hn.trans_lt rhs)
    have U:=le_measureReal_sdiff (μ:=(P n:Measure X)) (s₁:=S) (s₂:=F)
    linarith only [U,rf,rd]
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  have ep:0<ε/3:=by positivity
  filter_upwards [up E me (ε/3) ep,up Eᶜ me.compl (ε/3) ep] with n u v
  rw [probReal_compl_eq_one_sub me,probReal_compl_eq_one_sub me] at v
  simp only [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [v,hp],by linarith only [u,hp]⟩
#print axioms setwise_from_square_price
end KiwiLean.R033

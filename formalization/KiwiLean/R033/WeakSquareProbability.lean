import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic
/-! An original-law L² probability price passes to weak subsequential
limits for every Borel prefix event, even with no continuity at its
boundary; essential for discrete coefficient laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal Topology

theorem weak_square_probability {X:Type*}[TopologicalSpace X][MeasurableSpace X]
    [OpensMeasurableSpace X][HasOuterApproxClosed X](ν:Measure X)[IsFiniteMeasure ν][ν.OuterRegular]
    {P:ℕ→ProbabilityMeasure X}{μ:ProbabilityMeasure X}(weak:Tendsto P atTop (𝓝 μ))
    {C:ℝ}(cp:0<C)
    (dom:∀G:Set X,IsOpen G→∀ᶠ n:ℕ in atTop,((P n:Measure X).real G)^2≤C*ν.real G)
    (E:Set X):((μ:Measure X).real E)^2≤C*ν.real E:=by
  have O(G:Set X)(op:IsOpen G):((μ:Measure X).real G)^2≤C*ν.real G:=by
    let r:=sqrt (C*ν.real G)
    have r0:0≤r:=sqrt_nonneg _
    have maj:∀ᶠ n:ℕ in atTop,(P n:Measure X) G ≤ ENNReal.ofReal r:=by
      filter_upwards [dom G op] with n hn
      rw [←ENNReal.ofReal_toReal (measure_ne_top (P n:Measure X) G)]
      exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hn)
    have po:=ProbabilityMeasure.le_liminf_measure_open_of_tendsto weak op
    have bd:(μ:Measure X) G≤ENNReal.ofReal r:=po.trans (liminf_le_of_frequently_le' maj.frequently)
    have realB:=(ENNReal.toReal_le_toReal (measure_ne_top (μ:Measure X) G) ENNReal.ofReal_ne_top).mpr bd
    rw [ENNReal.toReal_ofReal r0] at realB
    have M:=pow_le_pow_left₀ (measureReal_nonneg (μ:=(μ:Measure X)) (s:=G)) realB 2
    exact M.trans_eq (Real.sq_sqrt (mul_nonneg cp.le measureReal_nonneg))
  by_contra! h
  let r:=((μ:Measure X).real E)^2/C
  have low:ν.real E<r:=(lt_div_iff₀ cp).2 (by simpa only [mul_comm] using h)
  have cut:ν E<ENNReal.ofReal r:=(ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top ν E)).2 low
  obtain ⟨G,sub,op,small⟩:=E.exists_isOpen_lt_of_lt (ENNReal.ofReal r) cut
  have b:ν.real G<r:=by
    have u:=(ENNReal.toReal_lt_toReal (measure_ne_top ν G) ENNReal.ofReal_ne_top).mpr small
    simpa only [Measure.real,ENNReal.toReal_ofReal (measureReal_nonneg.trans low.le)] using u
  have H:=O G op
  have m:=pow_le_pow_left₀ (measureReal_nonneg (μ:=(μ:Measure X)) (s:=E)) (measureReal_mono sub) 2
  have t:ν.real G*C<((μ:Measure X).real E)^2:=(lt_div_iff₀ cp).mp b
  linarith only [m,H,t]
#print axioms weak_square_probability
end KiwiLean.R033

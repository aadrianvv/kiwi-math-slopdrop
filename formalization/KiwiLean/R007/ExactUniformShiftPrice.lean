import KiwiLean.R007.MacroCompactMinimum
import KiwiLean.P4a.ScalarConcentration
/-! A uniform nonzero lower price and a uniform strip estimate on
arbitrarily many tests sharing one favorable Gaussian direction.
The constants don't depend on the grid cardinality or on correlations
among the remaining coordinates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
variable {Ω I:Type*}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P][Fintype I][Nonempty I]
def shiftedMin (a:I→ℝ)(z:(I→ℝ)×ℝ):ℝ:=⨅i,z.1 i+z.2*a i

theorem finite_shift_price (X:Ω→I→ℝ)(mx:Measurable X)(Z:Ω→ℝ)(mz:Measurable Z)
    (ind:IndepFun X Z P)(law:HasLaw Z (gaussianReal 0 1) P)(a:I→ℝ)
    {κ:ℝ}(kp:0<κ)(ak:∀i,κ≤a i)(level:ℝ){ε:ℝ}(ep:0≤ε)(R:ℝ):
    P.real {w|abs (shiftedMin a (X w,Z w)-level)≤ε}≤2*ε/κ ∧
    P {w|∀i,-R≤X w i}*(gaussianReal 0 1) (Ici (max 0 ((level+R)/κ))) ≤
       P {w|level≤shiftedMin a (X w,Z w)}:=by
  constructor
  · let A:Set ((I→ℝ)×ℝ):={z|abs (shiftedMin a z-level)≤ε}
    have ma:Measurable (shiftedMin a):=by
      apply Measurable.iInf;intro i
      exact ((measurable_pi_apply i).comp measurable_fst).add (measurable_snd.mul_const _)
    have am:MeasurableSet A:=measurableSet_le (continuous_abs.measurable.comp (ma.sub_const level)) measurable_const
    apply KiwiLean.P4a.independent_diameter mx mz ind law.map_eq am (by positivity)
    intro u s t st hs ht
    have low:shiftedMin a (u,s)+(t-s)*κ≤shiftedMin a (u,t):=by
      apply le_ciInf;intro i
      have l:shiftedMin a (u,s)≤u i+s*a i:=ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i
      have h:=mul_le_mul_of_nonneg_left (ak i) (sub_nonneg.mpr st)
      linarith only [l,h]
    change abs (shiftedMin a (u,s)-level)≤ε at hs
    change abs (shiftedMin a (u,t)-level)≤ε at ht
    apply (le_div_iff₀ kp).mpr;linarith only[(abs_le.mp hs).1,(abs_le.mp ht).2,low]
  · let A:Set (I→ℝ):={z|∀i,-R≤z i}
    let c:=max 0 ((level+R)/κ)
    have am:MeasurableSet A:=by
      change MeasurableSet {z:I→ℝ|∀i,-R≤z i}
      simp only [ofPred_forall]
      exact MeasurableSet.iInter (fun i=>measurableSet_le measurable_const (measurable_pi_apply i))
    have Zp: P (Z ⁻¹' Ici c)=(gaussianReal 0 1) (Ici c):=by
      rw [←law.map_eq,Measure.map_apply mz measurableSet_Ici]
    have eq:=ind.measure_inter_preimage_eq_mul A (Ici c) am measurableSet_Ici
    rw [Zp] at eq
    change P (X ⁻¹' A)*(gaussianReal 0 1) (Ici c)≤_
    rw[←eq];apply measure_mono;intro w hw
    have lo:∀i,-R≤X w i:=hw.1
    have zlo:c≤Z w:=hw.2
    have Pz:0≤Z w:=(le_max_left _ _).trans zlo
    have G:level+R≤Z w*κ:=(div_le_iff₀ kp).mp ((le_max_right _ _).trans zlo)
    change level≤⨅i,X w i+Z w*a i
    apply le_ciInf;intro i
    have hl:=mul_le_mul_of_nonneg_left (ak i) Pz
    linarith only [lo i,G,hl]
#print axioms finite_shift_price
end KiwiLean.R007.BlockFourier.MacroBridge

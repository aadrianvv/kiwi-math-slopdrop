import KiwiLean.P4a.ScalarConcentration
import Mathlib.Probability.HasLaw
/-! A density-relative anti-concentration bill for a common independent
normal direction. The outside mark may be arbitrarily rare, with no
division by its mass. A second bound prices the bona fide coupling
error under the original, smaller monitored event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroReserve
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal NNReal

theorem marked_normal_strip {S:Type*} [MeasurableSpace S] (μ:Measure S) (B:Set S)(mb:MeasurableSet B)
    (f:S→ℝ)(mf:Measurable f)(α u δ:ℝ)(pa:0<α)(dp:0≤δ):
    (μ.prod (gaussianReal 0 1)) {z|z.1∈B ∧ |f z.1+α*z.2-u|≤δ}
      ≤ ENNReal.ofReal (2*δ/α)*μ B:=by
  let E:Set (S×ℝ):={z| |f z.1+α*z.2-u|≤δ}
  have me:MeasurableSet E:=measurableSet_le
    (continuous_abs.measurable.comp (((mf.comp measurable_fst).add (measurable_const.mul measurable_snd)).sub measurable_const)) measurable_const
  have sm:MeasurableSet ({z:S×ℝ|z.1∈B ∧ |f z.1+α*z.2-u|≤δ}):=(mb.preimage measurable_fst).inter me
  rw [Measure.prod_apply sm]
  have F(x:S):gaussianReal 0 1 ((Prod.mk x)⁻¹' E)≤ENNReal.ofReal (2*δ/α):=by
    rw [←ENNReal.ofReal_toReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal (KiwiLean.P4a.standard_diameter (by positivity) ?_)
    rintro v hv w hw le
    change |f x+α*v-u|≤δ at hv
    change |f x+α*w-u|≤δ at hw
    apply (le_div_iff₀ pa).mpr
    nlinarith only[(abs_le.mp hw).2,(abs_le.mp hv).1]
  calc _ ≤ ∫⁻x,B.indicator (fun _=>ENNReal.ofReal (2*δ/α)) x ∂μ:=by
          apply lintegral_mono;intro x
          by_cases b:x∈B
          · rw [indicator_of_mem b]; exact (measure_mono (fun z hz=>hz.2)).trans (F x)
          · rw [indicator_of_notMem b]
            have ee:(Prod.mk x) ⁻¹' {z:S×ℝ|z.1∈B ∧ |f z.1+α*z.2-u|≤δ}=∅:=by ext v;simp[b]
            change gaussianReal 0 1 ((Prod.mk x)⁻¹' {z:S×ℝ|z.1∈B ∧ |f z.1+α*z.2-u|≤δ})≤0
            rw[ee,measure_empty]
       _ = _ :=by rw[lintegral_indicator mb];simp

theorem original_wall_strip {Ω S:Type*}[MeasurableSpace Ω][MeasurableSpace S]
    (P:Measure Ω)(μ:Measure S) (W:Ω→S)(Z:Ω→ℝ)
    (joint:MeasurePreserving (fun w=>(W w,Z w)) P (μ.prod (gaussianReal 0 1)))
    (f:S→ℝ)(mf:Measurable f)(A:Set Ω)(B:Set S)(mb:MeasurableSet B)
    (sub:A⊆W ⁻¹' B) (K:ℝ≥0∞)(bill:μ B≤K*P A)
    (X:Ω→ℝ)(α u δ ε:ℝ)(pa:0<α)(ep:0≤ε)(de:0≤δ) (cost:ℝ≥0∞)
    (bad:P {w|w∈A ∧ ε < |X w-(f (W w)+α*Z w)|}≤cost*P A):
    P {w|w∈A ∧ |X w-u|≤δ}≤(cost+ENNReal.ofReal (2*(δ+ε)/α)*K)*P A:=by
  let E:Set (S×ℝ):={z|z.1∈B ∧ |f z.1+α*z.2-u|≤δ+ε}
  have e:MeasurableSet E:=(mb.preimage measurable_fst).inter (measurableSet_le
    (continuous_abs.measurable.comp (((mf.comp measurable_fst).add (measurable_const.mul measurable_snd)).sub measurable_const)) measurable_const)
  let Y:=fun w=>f (W w)+α*Z w
  have incl:{w|w∈A ∧ |X w-u|≤δ}⊆ {w|w∈A ∧ ε < |X w-Y w|} ∪ (fun w=>(W w,Z w))⁻¹' E:=by
    rintro w ⟨hw,x⟩
    by_cases h:ε < |X w-Y w|
    · exact Or.inl ⟨hw,h⟩
    · refine Or.inr ⟨sub hw,?_⟩
      change |Y w-u|≤δ+ε
      apply abs_le.mpr
      have one:=abs_le.mp (le_of_not_gt h)
      have two:=abs_le.mp x
      constructor<;>linarith
  refine (measure_mono incl).trans ((measure_union_le _ _).trans ?_)
  rw [joint.measure_preimage e.nullMeasurableSet,add_mul,mul_assoc]
  exact add_le_add bad ((marked_normal_strip μ B mb f mf α u _ pa (add_nonneg de ep)).trans (mul_le_mul_right bill _))

#print axioms original_wall_strip
end KiwiLean.R007.BlockFourier.MacroReserve

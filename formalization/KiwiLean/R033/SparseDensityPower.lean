import KiwiLean.R033.SparseWeightInput
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.HasLaw
/-! Genuine high real moments, with uniform constants, for the product
of the positive- and negative-channel prices on one coupled physical block.
The coefficient marks may depend on both noise paths. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal

theorem real_power_le_ceil {z p:ℝ}(z0:0≤z)(p0:0≤p):
    z^p≤1+z^⌈p⌉₊:=by
  by_cases h:z≤1
  · exact (Real.rpow_le_one z0 h p0).trans (le_add_of_nonneg_right (pow_nonneg z0 _))
  · have one:1≤z:=le_of_not_ge h
    have le:=Real.rpow_le_rpow_of_exponent_le one (Nat.le_ceil p)
    rw [Real.rpow_natCast] at le
    exact le.trans (le_add_of_nonneg_left (by norm_num))

theorem all_orders_real_density {X:Type*}[MeasurableSpace X] (μ:Measure X)[IsProbabilityMeasure μ]
    (W:ℝ→X→ℝ)(mw:∀a,0<a→Measurable (W a))(wp:∀a,0<a→∀z,0≤W a z)
    (I:∀j:ℕ,∃C:ℝ,0<C ∧ ∀a:ℝ,0<a→Integrable (fun z=>W a z^j) μ ∧ (∫z,W a z^j ∂μ)≤C)
    {p:ℝ}(p0:0≤p):
    ∃C:ℝ,0<C ∧ ∀a:ℝ,0<a→Integrable (fun z=>W a z^p) μ ∧ (∫z,W a z^p ∂μ)≤C:=by
  obtain ⟨C,c0,J⟩:=I ⌈p⌉₊
  refine ⟨1+C,by linarith,?_⟩;intro a ap
  let f:=fun z=>W a z^p
  let g:=fun z=>1+W a z^⌈p⌉₊
  have B(z):f z≤g z:=real_power_le_ceil (wp a ap z) p0
  have A:Integrable g μ:=(integrable_const 1).add (J a ap).1
  have H:Integrable f μ:=A.mono' ((mw a ap).pow_const p).aestronglyMeasurable (ae_of_all _ (fun z=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (wp a ap z) p)];exact B z))
  refine ⟨H,(integral_mono H A B).trans ?_⟩
  change (∫z,1+W a z^⌈p⌉₊ ∂μ)≤1+C
  rw [integral_add (integrable_const 1) (J a ap).1,integral_const]
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using add_le_add le_rfl (J a ap).2

theorem both_channel_density_power {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    (μ:Measure X)[IsProbabilityMeasure μ](ν:Measure Y)[IsProbabilityMeasure ν]
    (U:Y→X×X)(law:MeasurePreserving U ν (μ.prod μ)){W:X→ℝ}
    (wm:Measurable W)(wp:∀x,0≤W x){p:ℝ}(I:Integrable (fun x=>W x^p) μ):
    Integrable (fun y=>(W (U y).1*W (U y).2)^p) ν ∧
    (∫y,(W (U y).1*W (U y).2)^p ∂ν)=(∫x,W x^p ∂μ)^2:=by
  let f:=fun x=>W x^p
  have mf:Measurable f:=wm.pow_const p
  let g:=fun x:X×X=>f x.1*f x.2
  have mg:Measurable g:=(mf.comp measurable_fst).mul (mf.comp measurable_snd)
  have ig:Integrable g (μ.prod μ):=by simpa only [g,f,smul_eq_mul] using I.smul_prod I
  have eq:(fun y=>(W (U y).1*W (U y).2)^p)=g∘U:=funext fun y=>Real.mul_rpow (wp _) (wp _)
  rw [eq]
  refine ⟨law.hasLaw.integrable_comp ig,(law.hasLaw.integral_comp mg.aestronglyMeasurable).trans ?_⟩
  rw [sq];exact integral_prod_mul f f
#print axioms all_orders_real_density
#print axioms both_channel_density_power
end KiwiLean.R033

import KiwiLean.R033.PrefixSectionFubini
/-! Change measure for arbitrary marks when two independent persistence
channels are conditioned simultaneously. The attached marks themselves
need not be independent of anything. The ordinary L² cost is multiplied
by the product of the two second moments of the section envelopes. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal MeasureTheory
theorem observable_section_fubini {X W:Type} [MeasurableSpace X] [MeasurableSpace W]
    (V:Measure X)(μ:Measure W)[IsProbabilityMeasure V][IsProbabilityMeasure μ]
    {A:Set (X×W)}(ma:MeasurableSet A){f:X→ℝ}(hf:Integrable f V):
    (∫z in A,f z.1 ∂V.prod μ)=∫x,f x*μ.real (Prod.mk x ⁻¹' A) ∂V:=by
  classical
  rw [←integral_indicator ma,integral_prod _ (hf.comp_fst μ |>.indicator ma)]
  apply integral_congr_ae
  filter_upwards [] with x
  have E:(fun w=>A.indicator (fun z:X×W=>f z.1) (x,w))=
      (Prod.mk x ⁻¹' A).indicator (fun _:W=>f x):=by
    funext w
    by_cases h:(x,w)∈A <;>simp [h]
  rw [E,integral_indicator (measurable_prodMk_left ma),integral_const]
  rw [measureReal_restrict_apply_univ,smul_eq_mul,mul_comm]

theorem real_l2_cauchy {Y:Type} [MeasurableSpace Y]{ν:Measure Y}{f g:Y→ℝ}
    (hf:MemLp f 2 ν)(hg:MemLp g 2 ν):
    (∫y,f y*g y ∂ν)^2≤(∫y,f y^2 ∂ν)*(∫y,g y^2 ∂ν):=by
  have h:=KiwiLean.P4a.row_cauchy hf (hg.toLp g)
  rw [←KiwiLean.P4a.sq_integral_toLp hg] at h
  have E:(∫y,f y*(hg.toLp g) y ∂ν)=∫y,f y*g y ∂ν:=
    integral_congr_ae (EventuallyEq.rfl.mul hg.coeFn_toLp)
  rwa [E] at h

theorem coupled_observable_price {Y W:Type} [MeasurableSpace Y] [MeasurableSpace W]
    (ν:Measure Y)(μ:Measure W)[IsProbabilityMeasure ν][IsProbabilityMeasure μ]
    {A:Set (Y×W)} (ma:MeasurableSet A)(Z:ℝ)(Zp:0<Z){g e:Y→ℝ}(g₂:MemLp g 2 ν)(e₂:MemLp e 2 ν)
    (e0:∀y,0≤e y)(dom:∀y,μ.real (Prod.mk y ⁻¹' A)≤Z*g y):
    ((∫z in A,e z.1 ∂ν.prod μ)/Z)^2≤(∫y,e y^2 ∂ν)*(∫y,g y^2 ∂ν):=by
  rw [observable_section_fubini ν μ ma (e₂.integrable (by norm_num))]
  let M:=fun y=>e y*μ.real (Prod.mk y ⁻¹' A)
  have nonneg:0≤∫y,M y ∂ν:=integral_nonneg (fun y=>mul_nonneg (e0 y) measureReal_nonneg)
  have B:(∫y,M y ∂ν)≤(∫y,e y*g y ∂ν)*Z:=by
    rw [←integral_mul_const]
    apply integral_mono_of_nonneg (ae_of_all _ (fun y=>mul_nonneg (e0 y) measureReal_nonneg))
      ((e₂.integrable_mul g₂).mul_const Z) (ae_of_all _ (fun y=>?_))
    change e y*μ.real (Prod.mk y ⁻¹' A)≤e y*g y*Z
    calc _ ≤ e y*(Z*g y):=mul_le_mul_of_nonneg_left (dom y) (e0 y)
         _ = _ :=by ring
  exact (pow_le_pow_left₀ (div_nonneg nonneg Zp.le) ((div_le_iff₀ Zp).mpr B) 2).trans (real_l2_cauchy e₂ g₂)

theorem product_density_moment {Y X V:Type}[MeasurableSpace Y][MeasurableSpace X][MeasurableSpace V]
    {ν:Measure Y}{μ:Measure X}{ρ:Measure V} [IsProbabilityMeasure μ][IsProbabilityMeasure ρ]
    {U:Y→X×V}(L:MeasurePreserving U ν (μ.prod ρ)){f:X→ℝ}{g:V→ℝ}(mf:Measurable f)(mg:Measurable g)
    (f₂:MemLp f 2 μ)(g₂:MemLp g 2 ρ):
    let w:=fun y=>f (U y).1*g (U y).2
    MemLp w 2 ν ∧ (∫y,w y^2 ∂ν)=(∫x,f x^2 ∂μ)*(∫x,g x^2 ∂ρ):=by
  let w:=fun z:X×V=>f z.1*g z.2
  have mw:Measurable w:=(mf.comp measurable_fst).mul (mg.comp measurable_snd)
  have I:Integrable (fun z:X×V=>w z^2) (μ.prod ρ):=by
    simpa only [w,mul_pow,smul_eq_mul] using f₂.integrable_sq.smul_prod g₂.integrable_sq
  have h:MemLp w 2 (μ.prod ρ):=(memLp_two_iff_integrable_sq mw.aestronglyMeasurable).2 I
  refine ⟨h.comp_measurePreserving L,?_⟩
  change (∫y,w (U y)^2 ∂ν)=_
  rw [←integral_map L.measurable.aemeasurable (mw.pow_const 2).aestronglyMeasurable,L.map_eq]
  simpa only [w,mul_pow] using (integral_prod_mul (μ:=μ) (ν:=ρ) (fun x=>f x^2) (fun x=>g x^2))
#print axioms coupled_observable_price
#print axioms product_density_moment
end KiwiLean.R033

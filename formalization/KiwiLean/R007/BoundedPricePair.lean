import KiwiLean.P4a.KernelPair
import KiwiLean.P4a.MovingJensen
/-! Pair two genuinely bounded endpoint Radon--Nikodym prices against a killed
transition. Bounds are only imposed almost everywhere in the reference law:
we pull them back through the actual endpoint-pair measure. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter KiwiLean.P4a KiwiLean.P4a.Moving
open scoped ENNReal RealInnerProductSpace
theorem bounded_price_pair {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure Ω} [IsFiniteMeasure Q] {ν : Measure S} [IsFiniteMeasure ν]
    {K : S × S → ℝ} {T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν} {X Y : Ω → S} (hk : KernelAction ν K T)
    (hx : Measurable X) (hy : Measurable Y)
    (law : Q.map (fun ω => (X ω,Y ω)) = (ν.prod ν).withDensity (fun p => ENNReal.ofReal (K p)))
    {f g : S → ℝ} (mf : Measurable f) (mg : Measurable g)
    (bf : ∀ᵐ x ∂ν, f x ∈ Icc 0 1) (bg : ∀ᵐ x ∂ν, g x ∈ Icc 0 1)
    {p q : Lp ℝ 2 ν} (ef : ⇑p =ᵐ[ν] f) (eg : ⇑q =ᵐ[ν] g) :
    ⟪p,T q⟫ = (∫⁻ w, ENNReal.ofReal (f (X w)) * ENNReal.ofReal (g (Y w)) ∂Q).toReal := by
  have H : Q.map (fun w => (X w,Y w)) ≪ ν.prod ν := law.symm ▸ withDensity_absolutelyContinuous _ _
  have px : ∀ᵐ w ∂Q, p (X w)=f (X w) ∧ f (X w)∈Icc 0 1 :=
    ae_of_ae_map (hx.prodMk hy).aemeasurable (p:=fun z => p z.1=f z.1 ∧ f z.1∈Icc 0 1)
      (H.ae_le (Measure.quasiMeasurePreserving_fst.ae (ef.and bf)))
  have py : ∀ᵐ w ∂Q, q (Y w)=g (Y w) ∧ g (Y w)∈Icc 0 1 :=
    ae_of_ae_map (hx.prodMk hy).aemeasurable (p:=fun z => q z.2=g z.2 ∧ g z.2∈Icc 0 1)
      (H.ae_le (Measure.quasiMeasurePreserving_snd.ae (eg.and bg)))
  have eq : (fun w => p (X w)*q (Y w)) =ᵐ[Q] fun w => f (X w)*g (Y w) :=
    by
      filter_upwards [px,py] with w h k
      exact congrArg₂ (·*·) h.1 k.1
  have nn : ∀ᵐ w ∂Q, 0≤f (X w)*g (Y w) := by
    filter_upwards [px,py] with w h j
    exact mul_nonneg h.2.1 j.2.1
  have m : Measurable (fun w => f (X w)*g (Y w)) := (mf.comp hx).mul (mg.comp hy)
  have hi : Integrable (fun w => f (X w)*g (Y w)) Q := by
    apply (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable
    filter_upwards [px,py,nn] with w h j k
    rw [Real.norm_eq_abs,abs_of_nonneg k]
    calc
      f (X w)*g (Y w) ≤ 1*g (Y w) := mul_le_mul_of_nonneg_right h.2.2 j.2.1
      _ ≤ 1 := by simpa only [one_mul] using j.2.2
  rw [hk.pair hx hy law (hi.congr eq.symm),integral_congr_ae eq,
    integral_eq_lintegral_of_nonneg_ae nn m.aestronglyMeasurable]
  apply congrArg ENNReal.toReal
  apply lintegral_congr_ae
  filter_upwards [px] with w h
  exact ENNReal.ofReal_mul h.2.1

theorem price_L2 {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure S} [IsFiniteMeasure μ] {Z : Ω → S}
    (mz : Measurable Z) (hl : P.map Z=μ) (A : Set Ω) (D : Set S) :
    ∃ p : Lp ℝ 2 (μ.restrict D), ⇑p =ᵐ[μ.restrict D] density P Z μ A ∧
      ∀ᵐ x ∂μ.restrict D, density P Z μ A x ∈ Icc 0 1 := by
  have h := (condition_memLp mz hl A).restrict (s:=D)
  exact ⟨h.toLp _,h.coeFn_toLp,ae_restrict_of_ae ((condition_le_one mz hl A).mono
    fun _ h => ⟨ENNReal.toReal_nonneg,h⟩)⟩

#print axioms bounded_price_pair
#print axioms price_L2
end KiwiLean.R007.Gaussian

import KiwiLean.P4a.MovingInflate
import KiwiLean.P4a.MovingKernel

/-! Compatibility of the canonical moving transition with any choice of
restricted density on the negative states. -/
namespace KiwiLean.P4a.Moving
open Filter MeasureTheory Measure Set
open scoped ENNReal
noncomputable section

variable {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} {D : Set E} [IsFiniteMeasure μ]

lemma density_restricted {F : Ω → E} {A : Set Ω} {k : E → ℝ}
    (hd : MeasurableSet D) (hm : Measurable k)
    (hn : ∀ᵐ x ∂μ.restrict D, 0 ≤ k x)
    (hp : traceLaw P F A = (μ.restrict D).withDensity (fun x ↦ ENNReal.ofReal (k x))) :
    density P F μ A =ᵐ[μ] D.indicator k := by
  rw [← withDensity_indicator hd] at hp
  have he := rnDeriv_withDensity μ (hm.ennreal_ofReal.indicator hd)
  filter_upwards [he,(ae_restrict_iff' hd).mp hn] with x hx hn'
  rw [density,hp,hx]
  by_cases hx' : x ∈ D
  · rw [indicator_of_mem hx',indicator_of_mem hx',ENNReal.toReal_ofReal (hn' hx')]
  rw [indicator_of_notMem hx',indicator_of_notMem hx',ENNReal.toReal_zero]

variable {K : E × E → ℝ}

lemma extend_kernel (hd : MeasurableSet D)
    (hk : MemLp K 2 ((μ.restrict D).prod (μ.restrict D))) :
    kernelOp μ ((D ×ˢ D).indicator K) = inflate hd (kernelOp (μ.restrict D) K) := by
  have hi : MemLp ((D ×ˢ D).indicator K) 2 (μ.prod μ) := by
    rw [memLp_indicator_iff_restrict (hd.prod hd).nullMeasurableSet,← Measure.prod_restrict]
    exact hk
  apply ContinuousLinearMap.ext
  intro v
  change _ = extend hd (kernelOp (μ.restrict D) K (trim D v))
  apply Lp.ext
  filter_upwards [kernelOp_apply hi v,extend_ae hd (kernelOp (μ.restrict D) K (trim D v)),
    (ae_restrict_iff' hd).mp (kernelOp_apply hk (trim D v))] with x hi' he' hk'
  rw [hi',he']
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx,hk' hx]
    have hw : (fun y ↦ (D ×ˢ D).indicator K (x,y) * v y) =
        D.indicator (fun y ↦ K (x,y) * v y) := by
      funext y
      by_cases hy : y ∈ D <;> simp [hx,hy]
    rw [hw,integral_indicator hd]
    exact integral_congr_ae (EventuallyEq.rfl.mul (trim_ae D v).symm)
  rw [indicator_of_notMem hx]
  simp [hx]

theorem transition_restricted {F : Ω → E × E} {A : Set Ω}
    (hd : MeasurableSet D) (hm : Measurable K)
    (hk : MemLp K 2 ((μ.restrict D).prod (μ.restrict D)))
    (hn : ∀ᵐ x ∂(μ.restrict D).prod (μ.restrict D), 0 ≤ K x)
    (hp : traceLaw P F A =
      ((μ.restrict D).prod (μ.restrict D)).withDensity (fun x ↦ ENNReal.ofReal (K x))) :
    transition P F μ A = inflate hd (kernelOp (μ.restrict D) K) := by
  rw [transition,← extend_kernel hd hk]
  rw [Measure.prod_restrict] at hk hn hp
  exact (kernelOp_congr ((memLp_indicator_iff_restrict (hd.prod hd).nullMeasurableSet).mpr hk)
    (density_restricted (hd.prod hd) hm hn hp).symm).symm

#print axioms density_restricted
#print axioms extend_kernel
#print axioms transition_restricted
end
end KiwiLean.P4a.Moving

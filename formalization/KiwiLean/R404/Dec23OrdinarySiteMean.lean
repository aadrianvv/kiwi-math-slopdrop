import KiwiLean.R404.Dec23SpatialTestCount
import KiwiLean.R404.Dec23GPSBumpExpectation
/-! Transfer ordinary unrooted laws of actual finite site sums to their
true single-root intensity. Translation invariance and second moments,
not a root-biased scaling-limit assumption, perform the transfer. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory
open scoped ENNReal Topology Classical BigOperators

def averageSiteLaw (p:Icc (0:ℝ) 1) (a:ℝ) (A:Finset Site) (E:Set Config):ProbabilityMeasure ℝ:=
  (⟨siteLaw p,inferInstance⟩:ProbabilityMeasure Config).map (cellAverage a A E)

theorem mean_of_ordinary_site_law {p:ℕ→Icc (0:ℝ) 1} {a:ℕ→ℝ} {A:ℕ→Finset Site} {E:ℕ→Set Config} {M:ℝ} (M0:0≤M)
    (bounds:∀ᶠ n in atTop,0≤a n ∧ 0<(A n).card ∧ MeasurableSet (E n) ∧
        (∫ω,(cellAverage (a n) (A n) (E n) ω)^2 ∂(siteLaw (p n)))≤M)
    {ν:ProbabilityMeasure ℝ} (weak:Tendsto (fun n=>averageSiteLaw (p n) (a n) (A n) (E n)) atTop (𝓝 ν)):
    Tendsto (fun n=>a n*(siteLaw (p n)).real (E n)) atTop (𝓝 (∫x:ℝ,max 0 x ∂(ν:Measure ℝ))):=by
  let g:=fun x:ℝ=>max 0 x
  have gc:Continuous g:=continuous_const.max continuous_id
  have nn (x):0≤g x:=le_max_left _ _
  let Y:=fun n=>cellAverage (a n) (A n) (E n)
  have he (n:ℕ) (ap:0≤a n) (ω):g (Y n ω)=Y n ω:=max_eq_right (cellAverage_nonneg ap _ _ _)
  have sec:∀ᶠ n in atTop,GPSBump.Second (averageSiteLaw (p n) (a n) (A n) (E n):Measure ℝ) g M:=by
    filter_upwards [bounds] with n ⟨ap,_,me,H⟩
    have hm:=cellAverage_measurable (a n) (A n) me
    change Integrable (fun x=>g x^2) (Measure.map (Y n) (siteLaw (p n))) ∧ _
    have gm:=gc.measurable.pow_const 2
    refine ⟨(integrable_map_measure gm.aestronglyMeasurable hm.aemeasurable).mpr ?_,?_⟩
    · simpa only [Function.comp_def,he n ap,Y] using cellAverage_integrable_sq (p n) ap (A n) me
    · change ∫x,g x^2 ∂(Measure.map (Y n) (siteLaw (p n)))≤M
      rw [integral_map hm.aemeasurable gm.aestronglyMeasurable]
      simpa only [he n ap] using H
  refine (GPSBump.expected_of_second weak gc nn M0 sec).congr' ?_
  filter_upwards [bounds] with n ⟨ap,pos,me,_⟩
  have hm:=cellAverage_measurable (a n) (A n) me
  change (∫x,g x ∂(Measure.map (Y n) (siteLaw (p n))))=_
  rw [integral_map hm.aemeasurable gc.measurable.aestronglyMeasurable]
  simpa only [he n ap,Y] using cellAverage_integral (p n) (a n) (A n) pos me

#print axioms mean_of_ordinary_site_law
end KiwiLean.R404.Triangular.RecordCross
end

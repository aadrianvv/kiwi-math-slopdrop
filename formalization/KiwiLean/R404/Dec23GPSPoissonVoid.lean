import KiwiLean.R404.Dec23GPSFinitePoissonCloud

/-! Exact void law of the genuine count-and-iid Poisson sampler,
including zero intensity, for every measurable subset (not just closed
or continuous-test cells). -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators Classical
namespace KiwiLean.R404.GPSPoisson

variable {Z:Type*} [MeasurableSpace Z]
def avoids (A:Set Z):Set (Cloud Z):={c|∀j<c.1,c.2 j∉A}

omit [MeasurableSpace Z] in
private theorem void_product (A:Set Z) (c:Cloud Z) :
    sampleRead (Aᶜ.indicator (1:Z→ℝ)) c=(avoids A).indicator 1 c := by
  by_cases h:c∈avoids A
  · rw [indicator_of_mem h];change (∏j : Finset.range c.1,Aᶜ.indicator 1 (c.2 j.val))=1
    exact Finset.prod_eq_one (fun j _=>indicator_of_mem (show c.2 j.val∈Aᶜ from h j.val (Finset.mem_range.mp j.property)) _)
  · rw [indicator_of_notMem h]
    change ¬∀j<c.1,c.2 j∉A at h
    obtain ⟨j,mark⟩:=not_forall.mp h
    obtain ⟨less,hit⟩:=not_forall.mp mark
    have inside:c.2 j∈A:=not_not.mp hit
    let k:Finset.range c.1:=⟨j,Finset.mem_range.mpr less⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (indicator_of_notMem (show c.2 k.val∉Aᶜ from fun o=>o inside) 1)

theorem measurable_avoids (A:Set Z) (m:MeasurableSet A):MeasurableSet (avoids A) := by
  have E:avoids A=sampleRead (Aᶜ.indicator (1:Z→ℝ)) ⁻¹' ({1}:Set ℝ):=by
    ext c;change c∈avoids A↔sampleRead _ c=1;rw [void_product]
    by_cases h:c∈avoids A <;> simp [h]
  exact E ▸ (sample_meas (measurable_const.indicator m.compl)) (measurableSet_singleton 1)

theorem sample_void (p:ProbabilityMeasure Z) (r:ℝ≥0) (A:Set Z) (m:MeasurableSet A) :
    (sampleLaw p r).real (avoids A)=Real.exp (-((r:ℝ)*(p:Measure Z).real A)) := by
  have unit (z:Z):Aᶜ.indicator (1:Z→ℝ) z∈Icc (0:ℝ) 1:=by by_cases h:z∈Aᶜ <;> simp [h]
  have H:=sample_kernel (h:=Aᶜ.indicator (1:Z→ℝ)) p r (measurable_const.indicator m.compl) unit
  rw [show sampleRead (Aᶜ.indicator (1:Z→ℝ)) = (avoids A).indicator 1 from funext (void_product A)] at H
  rw [integral_indicator_one (measurable_avoids A m),integral_indicator_one m.compl] at H
  have v:=measureReal_add_measureReal_compl (μ:=(p:Measure Z)) m
  rw [probReal_univ] at v
  rwa [show (p:Measure Z).real Aᶜ-1= -(p:Measure Z).real A by linarith only [v],mul_neg] at H

variable [Nonempty Z]

theorem actual_void (μ:FiniteMeasure Z) (A:Set Z) (m:MeasurableSet A):
    (actualCloud μ).real (avoids A)=Real.exp (-(μ:Measure Z).real A) := by
  rw [actualCloud,sample_void _ _ A m]
  have mass:(μ:Measure Z)=μ.mass • (μ.normalize:Measure Z):=
    congrArg (fun q:FiniteMeasure Z=>(q:Measure Z)) μ.self_eq_mass_smul_normalize
  congr 2
  conv_rhs=>rw [mass,measureReal_nnreal_smul_apply]

#print axioms actual_void
end KiwiLean.R404.GPSPoisson

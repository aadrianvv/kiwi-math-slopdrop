import KiwiLean.R404.Dec23GPSAtomicPivotalMean
/-! Actual evaluation on an OPEN set, not a continuous test. Integrate the indicator,
which is safe on every discrete marked finite configuration even when some atoms lie exactly on its boundary. -/
noncomputable section
namespace KiwiLean.R404.GPSBump
open Set MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
variable {Z I Ω:Type*} [MeasurableSpace Z]
theorem literal_set_mass {U:Set Z}(hU:MeasurableSet U)(S:Finset I)(a:ℝ≥0)(z:I→Z)(A:I→Set Ω)(w:Ω):
  ((pivots S a z A w:FiniteMeasure Z):Measure Z).real U =
   a.val * ∑i∈S,(A i).indicator (fun _=>U.indicator (fun _=>(1:ℝ)) (z i)) w :=by
 let b:Z→ℝ:=U.indicator (fun _=>1)
 let m(i:S):FiniteMeasure Z:=if siteBits S A w i then atom (z i) else 0
 have ib (μ:FiniteMeasure Z):Integrable b (μ:Measure Z):=(integrable_const 1).indicator hU
 have used (μ:FiniteMeasure Z):(μ:Measure Z).real U=∫x,b x ∂(μ:Measure Z):=by
   rw [integral_indicator_const 1 hU,smul_eq_mul,mul_one]
 rw [used]
 change (∫x,b x ∂((a • ∑i:S,m i:FiniteMeasure Z):Measure Z)) = _
 rw [FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_sum,integral_smul_nnreal_measure,
   integral_finsetSum_measure (fun (i:S) _=>ib (m i))]
 congr 1
 rw [←Finset.sum_attach S]
 apply Finset.sum_congr rfl
 intro i _
 by_cases yes:w∈A i
 · have eq:m i=atom (z i):=by simp [m,siteBits,yes]
   rw [eq,indicator_of_mem yes]
   exact integral_dirac' _ _ (measurable_const.indicator hU).stronglyMeasurable
 · simp [m,siteBits,yes]
theorem expected_set_mass [MeasurableSpace Ω] (μ:Measure Ω)[IsProbabilityMeasure μ]
   {U:Set Z}(hU:MeasurableSet U)(S:Finset I)(a:ℝ≥0)(z:I→Z)(A:I→Set Ω)(ma:∀i∈S,MeasurableSet (A i)):
 (∫w,((pivots S a z A w:FiniteMeasure Z):Measure Z).real U ∂μ) =
  a.val * ∑i∈S, μ.real (A i)*U.indicator (fun _=>(1:ℝ)) (z i) :=by
 simp_rw [literal_set_mass hU]
 rw [integral_const_mul,integral_finsetSum _ (fun i hi=>(integrable_const _).indicator (ma i hi))]
 congr 1
 exact Finset.sum_congr rfl (fun i hi=>integral_indicator_const _ (ma i hi))
#print axioms literal_set_mass
#print axioms expected_set_mass
end KiwiLean.R404.GPSBump

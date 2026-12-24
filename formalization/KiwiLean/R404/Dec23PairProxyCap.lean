import KiwiLean.R404.Dec23PhysicalPairDiagram
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
/-! Pair-only test calibration: weak convergence costs no fine-cell uniform
integrability. Cap the proxy, not the physical volume. The cap error uses
only the single coarse rooted second moment with a uniform geometric bound. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction Classical
variable {β:Type*} [Fintype β]

def cappedPairDiagram {φ:ℝ→ℝ}(hc:Continuous φ)(far:β→Finset β){M:ℝ}(mp:0≤M):
    BoundedContinuousFunction (PairDiagram β) ℝ:=
  BoundedContinuousFunction.mkOfBound ⟨fun d=>min M (max 0 (pairAreaProbe far φ d)),
    continuous_const.min (continuous_const.max (continuous_pairAreaProbe far hc))⟩ M fun x y=>by
    change dist (min M (max 0 (pairAreaProbe far φ x))) (min M (max 0 (pairAreaProbe far φ y)))≤M
    rw [Real.dist_eq]
    have bounds d:0≤min M (max 0 (pairAreaProbe far φ d)) ∧ min M (max 0 (pairAreaProbe far φ d))≤M:=
      ⟨le_min mp (le_max_left _ _),min_le_left _ _⟩
    exact abs_le.mpr ⟨by linarith only [(bounds x).1,(bounds y).2],by linarith only [(bounds x).2,(bounds y).1]⟩

set_option synthInstance.maxSize 512 in
theorem capped_pair_diagram_means {J:Type*}{l:Filter J}{μ:J→ProbabilityMeasure (PairDiagram β)}{ν:ProbabilityMeasure (PairDiagram β)}
    (weak:Tendsto μ l (𝓝 ν)){φ:ℝ→ℝ}(hc:Continuous φ)(far:β→Finset β){M:ℝ}(mp:0≤M):
    Tendsto (fun j=>∫d,min M (max 0 (pairAreaProbe far φ d)) ∂(μ j:Measure (PairDiagram β))) l
      (𝓝 (∫d,min M (max 0 (pairAreaProbe far φ d)) ∂(ν:Measure (PairDiagram β)))):=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak (cappedPairDiagram hc far mp)


theorem one_sided_cap_price {x y M:ℝ}(xn:0≤x)(mp:0<M):
    |x-min M (max 0 y)|≤|x-y|+x^2/M:=by
  have sq:0≤x^2/M:=div_nonneg (sq_nonneg _) mp.le
  by_cases yn:0≤y
  · rw [max_eq_right yn]
    by_cases ym:y≤M
    · rw [min_eq_right ym]
      linarith only [sq]
    · rw [min_eq_left (le_of_not_ge ym)]
      by_cases xm:x≤M
      · rw [abs_of_nonpos (sub_nonpos.mpr xm)]
        linarith only [neg_abs_le (x-y),le_of_not_ge ym,sq]
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge xm))]
        have large:x≤x^2/M:=(le_div_iff₀ mp).mpr (by nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge xm) xn])
        linarith only [large,mp,abs_nonneg (x-y)]
  · rw [max_eq_left (le_of_not_ge yn),min_eq_right mp.le,sub_zero,abs_of_nonneg xn]
    linarith only [le_abs_self (x-y),le_of_not_ge yn,sq]

theorem cap_integral_comparison {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)
    (X Y V:Ω→ℝ){M:ℝ}(mp:0<M)(I:Integrable X μ)(IX:Integrable (fun t=>X t^2) μ)(IV:Integrable V μ)
    (IC:Integrable (fun t=>min M (max 0 (Y t))) μ)(nonneg:∀t,0≤X t)(price:∀t,|X t-Y t|≤V t):
    |(∫t,X t ∂μ)-(∫t,min M (max 0 (Y t)) ∂μ)|≤(∫t,V t ∂μ)+(∫t,X t^2 ∂μ)/M:=by
  let C:=fun t=>min M (max 0 (Y t))
  have IW:=IX.div_const M
  rw [←integral_sub I IC]
  calc _≤∫t,|X t-C t| ∂μ:=by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t=>X t-C t)
       _≤∫t,V t+(X t)^2/M ∂μ:=integral_mono (I.sub IC).abs (IV.add IW)
          (fun t=>(one_sided_cap_price (y:=Y t) (nonneg t) mp).trans (add_le_add (price t) le_rfl))
       _=_:=by rw [integral_add IV IW,integral_div]

#print axioms capped_pair_diagram_means
#print axioms cap_integral_comparison
end KiwiLean.R404.Triangular.RecordCross
end

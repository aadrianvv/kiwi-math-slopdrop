import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Weak products of the genuine finite rare-event mark laws, without
dividing the eventual answer by rare acceptance. Only positive
limiting masses of the two truncations are required for
normalization. A third probability measure is treated as a finite
measure of mass one. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

theorem finite_prod_eq_scaled_normalized {α β:Type*}
    [MeasurableSpace α][MeasurableSpace β][Nonempty α][Nonempty β]
    (μ:FiniteMeasure α)(ν:FiniteMeasure β):
    μ.prod ν=(μ.mass*ν.mass) • (μ.normalize.prod ν.normalize).toFiniteMeasure:=by
  calc μ.prod ν=(μ.mass • μ.normalize.toFiniteMeasure).prod (ν.mass • ν.normalize.toFiniteMeasure):=by
        rw [←μ.self_eq_mass_smul_normalize,←ν.self_eq_mass_smul_normalize]
    _=_:=by
      apply Subtype.ext
      change ((μ.mass • μ.normalize.toFiniteMeasure).prod
          (ν.mass • ν.normalize.toFiniteMeasure)).toMeasure=_
      simp only [FiniteMeasure.toMeasure_prod,FiniteMeasure.toMeasure_smul,
        ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
      rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
      rfl

theorem finite_product_weak {α β ι:Type*}
    [MeasurableSpace α][MeasurableSpace β][Nonempty α][Nonempty β]
    [TopologicalSpace α][TopologicalSpace β][SecondCountableTopology α][SecondCountableTopology β]
    [PseudoMetrizableSpace α][PseudoMetrizableSpace β][OpensMeasurableSpace α][OpensMeasurableSpace β]
    {l:Filter ι}{μs:ι→FiniteMeasure α}{νs:ι→FiniteMeasure β}
    {μ:FiniteMeasure α}{ν:FiniteMeasure β}
    (hμ:Tendsto μs l (𝓝 μ))(hν:Tendsto νs l (𝓝 ν))
    (nzμ:μ≠0)(nzν:ν≠0):
    Tendsto (fun n=>(μs n).prod (νs n)) l (𝓝 (μ.prod ν)):=by
  have P := FiniteMeasure.tendsto_normalize_of_tendsto hμ nzμ
  have Q := FiniteMeasure.tendsto_normalize_of_tendsto hν nzν
  have pq : Tendsto (fun n=>(μs n).normalize.prod (νs n).normalize) l
      (𝓝 (μ.normalize.prod ν.normalize)):=
    (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (P.prodMk_nhds Q))
  rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds] at pq
  have M := hμ.mass.mul hν.mass
  have V := M.smul pq
  rw [←finite_prod_eq_scaled_normalized μ ν] at V
  exact V.congr (fun n=>(finite_prod_eq_scaled_normalized (μs n) (νs n)).symm)

theorem finite_pair_then_probability_weak {α β γ ι:Type*}
    [MeasurableSpace α][MeasurableSpace β][MeasurableSpace γ]
    [Nonempty α][Nonempty β][Nonempty γ]
    [TopologicalSpace α][TopologicalSpace β][TopologicalSpace γ]
    [SecondCountableTopology α][SecondCountableTopology β][SecondCountableTopology γ]
    [PseudoMetrizableSpace α][PseudoMetrizableSpace β][PseudoMetrizableSpace γ]
    [OpensMeasurableSpace α][OpensMeasurableSpace β][OpensMeasurableSpace γ]
    {l:Filter ι}{μs:ι→FiniteMeasure α}{νs:ι→FiniteMeasure β}{κs:ι→ProbabilityMeasure γ}
    {μ:FiniteMeasure α}{ν:FiniteMeasure β}{κ:ProbabilityMeasure γ}
    (hμ:Tendsto μs l (𝓝 μ))(hν:Tendsto νs l (𝓝 ν))(hκ:Tendsto κs l (𝓝 κ))
    (nzμ:μ≠0)(nzν:ν≠0):
    Tendsto (fun n=>((μs n).prod (νs n)).prod (κs n).toFiniteMeasure) l
      (𝓝 ((μ.prod ν).prod κ.toFiniteMeasure)):=by
  have P:=finite_product_weak hμ hν nzμ nzν
  have nz:(μ.prod ν)≠0:=by
    intro h
    have H := (μ.prod ν).mass_zero_iff.mpr h
    rw [FiniteMeasure.mass_prod] at H
    exact (mul_ne_zero (μ.mass_nonzero_iff.mpr nzμ) (ν.mass_nonzero_iff.mpr nzν)) H
  rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds] at hκ
  exact finite_product_weak P hκ nz κ.toFiniteMeasure_nonzero

#print axioms finite_product_weak
#print axioms finite_pair_then_probability_weak
end KiwiLean.R007.PartitionSmooth

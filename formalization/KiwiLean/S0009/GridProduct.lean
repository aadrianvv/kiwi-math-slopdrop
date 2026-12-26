import KiwiLean.S0009.GridBrownian
import KiwiLean.S0009.GridBlocks
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Product convergence of the normalized grid increments, tested on any open set. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace Grid
variable {μ : Measure Path} [IsProbabilityMeasure μ]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ≥0 → Ω → ℝ} {K : ℕ}

lemma increment_open (B : IsBrownianReal X P) (S : Simple μ)
    {V : Set (Fin K → ℝ)} (hv : IsOpen V) {c : ℝ}
    (lt : c < P.real {ω | (fun i => increment X i ω) ∈ V}) :
    ∀ᶠ m : ℕ in atTop, c < μ.real {w | (fun i => block m i w) ∈ V} := by
  rcases lt_or_ge c 0 with hc|hc
  · exact Eventually.of_forall fun _ => hc.trans_le measureReal_nonneg
  let L : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  let D (m : ℕ) : ProbabilityMeasure ℝ :=
    ⟨μ.map (normSum m), (Measure.isProbabilityMeasure_map_iff ((normSum_clt S).forall_aemeasurable m)).mpr inferInstance⟩
  have t : Tendsto D atTop (𝓝 L) := by
    have e := (normSum_clt S).tendsto
    simpa [D,L,Measure.map_id] using e
  have t' : Tendsto (fun m => ProbabilityMeasure.pi (fun _ : Fin K => D m)) atTop
      (𝓝 (ProbabilityMeasure.pi (fun _ : Fin K => L))) :=
    ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun _ => t)
  have e := ProbabilityMeasure.le_liminf_measure_open_of_tendsto t' hv
  have E : P {ω | (fun i => increment X i ω) ∈ V} =
      (ProbabilityMeasure.pi (fun _ : Fin K => L) : Measure (Fin K → ℝ)) V := by
    have hm (i : Fin K) := (increment_law B i).aemeasurable
    change P ((fun ω (i : Fin K) => increment X i ω) ⁻¹' V) = _
    rw [← Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval hm) hv.measurableSet,
        (increment_indep B).map_fun_eq_pi_map hm]
    exact congrArg (fun M => Measure.pi M V) (funext fun i => (increment_law B i).map_eq)
  have F (m : ℕ) : μ {w | (fun i => block m i w) ∈ V} =
      (ProbabilityMeasure.pi (fun _ : Fin K => D m) : Measure (Fin K → ℝ)) V := by
    change μ ((fun w (i : Fin K) => block m i w) ⁻¹' V) = _
    have hm (i : Fin K) := (measurable_block m i).aemeasurable (μ := μ)
    rw [← Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval hm) hv.measurableSet,
        (block_indep S m).map_fun_eq_pi_map hm]
    exact congrArg (fun M => Measure.pi M V) (funext (block_map S m))
  unfold Measure.real at lt ⊢
  rw [E, ← ENNReal.toReal_ofReal hc] at lt
  have d := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mp lt
  filter_upwards [eventually_lt_of_lt_liminf (d.trans_le e)] with m h
  rw [F, ← ENNReal.toReal_ofReal hc]
  exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr h

end Grid

end KiwiLean.S0009

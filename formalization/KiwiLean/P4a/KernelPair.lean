import KiwiLean.P4a.KernelAction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The kernel operator is a contraction when the two marginals of
the represented pair of endpoints are both dominated by the base law. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω]
    {ν : Measure S} {P : Measure Ω} {X Y : Ω → S}
    {K : S × S → ℝ} {T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν}

theorem dominated_pull (hX : Measurable X) (hd : P.map X ≤ ν) (f : Lp ℝ 2 ν) :
    ∃ g : Lp ℝ 2 P, ⇑g =ᵐ[P] f ∘ X ∧ ‖g‖ ≤ ‖f‖ := by
  have hf := (Lp.memLp f).mono_measure hd
  have h := hf.comp_of_map hX.aemeasurable
  refine ⟨h.toLp _,h.coeFn_toLp,?_⟩
  rw [Lp.norm_toLp,Lp.norm_def,← eLpNorm_map_measure hf.aestronglyMeasurable hX.aemeasurable]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (eLpNorm_mono_measure _ hd)

variable [IsFiniteMeasure ν]

theorem KernelAction.pair (h : KernelAction ν K T) (hX : Measurable X) (hY : Measurable Y)
    (hp : P.map (fun ω ↦ (X ω,Y ω)) =
      (ν.prod ν).withDensity (fun p ↦ ENNReal.ofReal (K p)))
    {f g : Lp ℝ 2 ν} (hi : Integrable (fun ω ↦ g (X ω) * f (Y ω)) P) :
    ⟪g,T f⟫ = ∫ ω, g (X ω) * f (Y ω) ∂P := by
  let F (z : S × S) := g z.1 * f z.2
  have hm : Measurable F := ((Lp.stronglyMeasurable g).measurable.comp measurable_fst).mul
    ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  have he : Integrable F (P.map (fun ω ↦ (X ω,Y ω))) :=
    (integrable_map_measure hm.aestronglyMeasurable (hX.prodMk hY).aemeasurable).mpr hi
  have ht : ∀ᵐ z ∂ν.prod ν, ENNReal.ofReal (K z) < ⊤ := Eventually.of_forall fun _ ↦
    ENNReal.ofReal_lt_top
  rw [hp,integrable_withDensity_iff_integrable_smul' h.meas.ennreal_ofReal ht] at he
  change ⟪g,T f⟫ = ∫ ω, F (X ω,Y ω) ∂P
  rw [L2.inner_def,← integral_map (hX.prodMk hY).aemeasurable hm.aestronglyMeasurable,hp,
    integral_withDensity_eq_integral_toReal_smul h.meas.ennreal_ofReal ht,
    integral_prod _ he]
  apply integral_congr_ae
  filter_upwards [h.row f,Measure.ae_ae_of_ae_prod h.nonneg] with x hx hK
  rw [Real.inner_apply,hx.2,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hK] with y hy
  rw [smul_eq_mul,ENNReal.toReal_ofReal hy]
  exact mul_left_comm _ _ _

theorem KernelAction.contraction (h : KernelAction ν K T) (hX : Measurable X)
    (hY : Measurable Y) (hx : P.map X ≤ ν) (hy : P.map Y ≤ ν)
    (hp : P.map (fun ω ↦ (X ω,Y ω)) =
      (ν.prod ν).withDensity (fun p ↦ ENNReal.ofReal (K p))) : ‖T‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound T zero_le_one
  intro f
  rw [one_mul]
  obtain ⟨g,hg,hg'⟩ := dominated_pull hX hx (T f)
  obtain ⟨v,hv,hv'⟩ := dominated_pull hY hy f
  have hi : Integrable (fun ω ↦ T f (X ω) * f (Y ω)) P :=
    ((Lp.memLp g).integrable_mul (Lp.memLp v)).congr (hg.mul hv)
  have he : ⟪T f,T f⟫ = ⟪g,v⟫ := by
    rw [h.pair hX hY hp hi,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg,hv] with ω hw hw'
    rw [Real.inner_apply,hw,hw']
    rfl
  have hl := (real_inner_le_norm g v).trans
    (mul_le_mul hg' hv' (norm_nonneg _) (norm_nonneg _))
  rw [← he,real_inner_self_eq_norm_sq,pow_two] at hl
  rcases (norm_nonneg (T f)).eq_or_lt with hz|hz
  · exact hz.symm.le.trans (norm_nonneg f)
  exact le_of_mul_le_mul_left hl hz

#print axioms KernelAction.pair
#print axioms KernelAction.contraction
end
end KiwiLean.P4a

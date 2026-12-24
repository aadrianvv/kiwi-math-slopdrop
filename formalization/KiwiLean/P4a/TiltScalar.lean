import KiwiLean.P4a.IsonormalLaw

/-! Exact rank-one shift cost for a standard scalar Gaussian, including
the L² bound needed for the law at the start of the killed evolution. -/
namespace KiwiLean.P4a.Isonormal
open Set MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal
noncomputable section

def tilt (a x : ℝ) := exp (a*x - a^2/2)

theorem tilt_meas (a : ℝ) : Measurable (tilt a) := by unfold tilt; fun_prop

theorem tilt_gaussian (a : ℝ) :
    gaussianReal a 1 = (gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (tilt a x)) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (tilt_meas _).ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.mul_apply,gaussianPDF,gaussianPDF,← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  simp only [gaussianPDFReal,NNReal.coe_one,tilt,mul_assoc,← Real.exp_add]
  ring_nf

variable {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} [MeasurableSpace ι] {Y : Ω → ι}

theorem tilt_L2 (hX : Measurable X) (hg : HasLaw X (gaussianReal 0 1) P) (a : ℝ) :
    MemLp (fun ω ↦ tilt a (X ω)) 2 P := by
  apply (memLp_two_iff_integrable_sq ((tilt_meas a).comp hX).aestronglyMeasurable).mpr
  have hh : Integrable (fun x ↦ exp ((2*a)*x)) (P.map X) := by
    rw [hg.map_eq]
    exact integrable_exp_mul_gaussianReal _
  refine ((hh.comp_measurable hX).mul_const (exp (-(a^2)))).congr ?_
  exact Eventually.of_forall fun ω ↦ by
    simp only [Function.comp_apply,tilt,pow_two,← Real.exp_add]
    ring_nf

theorem pull_density {f : ι → ℝ≥0∞} (hY : Measurable Y) (hf : Measurable f) :
    (P.withDensity (fun ω ↦ f (Y ω))).map Y = (P.map Y).withDensity f := by
  ext1 A hA
  rw [Measure.map_apply hY hA,withDensity_apply _ (hY hA),
    withDensity_apply _ hA,setLIntegral_map hA hf hY]

theorem tilt_pair [IsProbabilityMeasure P] (hX : Measurable X)
    (hg : HasLaw X (gaussianReal 0 1) P) (hY : Measurable Y) (hi : IndepFun X Y P) (a : ℝ) :
    P.map (fun ω ↦ (X ω+a,Y ω)) =
      (P.withDensity (fun ω ↦ ENNReal.ofReal (tilt a (X ω)))).map (fun ω ↦ (X ω,Y ω)) := by
  have hf : Measurable (fun ω ↦ X ω + a) := hX.add_const _
  have hi' : IndepFun (fun ω ↦ X ω + a) Y P :=
    hi.comp (measurable_id.add_const a) measurable_id
  have hp := pull_density (P := P) (hX.prodMk hY) (((tilt_meas a).comp measurable_fst).ennreal_ofReal)
  rw [hi.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,hg.map_eq] at hp
  rw [hi'.map_prod_eq_prod_map_map hf.aemeasurable hY.aemeasurable,
    (gaussianReal_add_const hg a).map_eq,zero_add,tilt_gaussian,
    prod_withDensity_left (tilt_meas a).ennreal_ofReal]
  exact hp.symm

#print axioms tilt_L2
#print axioms tilt_pair
end
end KiwiLean.P4a.Isonormal

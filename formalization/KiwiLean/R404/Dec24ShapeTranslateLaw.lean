import KiwiLean.R404.Dec24ShapeCenterAgreement
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
/-! An everywhere-continuous extension of markovian translation on
the locus of unit-mass measures. Padding by just the missing mass
makes normalization continuous even at the zero measure, while
leaving every actual compact mass-one cluster completely unchanged. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
def padded (μ:ShapeSpace):ShapeSpace :=
  μ + (1-μ.mass) • (diracProba (0:ℝ×ℝ)).toFiniteMeasure
theorem padded_mass (μ:ShapeSpace):(padded μ).mass=μ.mass+(1-μ.mass):=by
  change (μ+(1-μ.mass) • (diracProba (0:ℝ×ℝ)).toFiniteMeasure) univ=μ.mass+(1-μ.mass)
  rw [FiniteMeasure.coeFn_add,Pi.add_apply,FiniteMeasure.smul_apply]
  change μ.mass+(1-μ.mass)*(diracProba (0:ℝ×ℝ)).toFiniteMeasure.mass=_
  rw [ProbabilityMeasure.mass_toFiniteMeasure,mul_one]
theorem padded_ne_zero (μ:ShapeSpace):padded μ≠0:=by
  apply (FiniteMeasure.mass_nonzero_iff _).mp
  rw [padded_mass]
  by_cases zero:μ.mass=0
  · simp [zero]
  · exact (add_pos_of_pos_of_nonneg (pos_iff_ne_zero.mpr zero) zero_le).ne'
theorem continuous_padded:Continuous padded:=
  continuous_id.add ((continuous_const.sub FiniteMeasure.continuous_mass).smul continuous_const)
def readProba (μ:ShapeSpace):ProbabilityMeasure (ℝ×ℝ):=(padded μ).normalize
theorem continuous_readProba:Continuous readProba:=continuous_iff_continuousAt.mpr fun μ=>
  FiniteMeasure.tendsto_normalize_of_tendsto (continuous_padded.tendsto μ) (padded_ne_zero μ)
theorem readProba_eq {μ:ShapeSpace}(h:μ.mass=1):(readProba μ:Measure (ℝ×ℝ))=μ:=by
  have p:padded μ=μ:=by simp [padded,h]
  have nz:μ≠0:=(FiniteMeasure.mass_nonzero_iff _).mp (by rw [h];exact one_ne_zero)
  rw [readProba,p,FiniteMeasure.toMeasure_normalize_eq_of_nonzero μ nz,h,inv_one,one_smul]
def translated (μ:ShapeSpace)(a:ℝ×ℝ):ShapeSpace :=
  (((readProba μ).prod (diracProba a)).map (fun q:(ℝ×ℝ)×(ℝ×ℝ)=>q.1-q.2)).toFiniteMeasure
theorem continuous_translated:Continuous (fun q:ShapeSpace×(ℝ×ℝ)=>translated q.1 q.2):=
  ProbabilityMeasure.toFiniteMeasure_continuous.comp ((ProbabilityMeasure.continuous_map (continuous_fst.sub continuous_snd)).comp
    (ProbabilityMeasure.continuous_prod.comp ((continuous_readProba.comp continuous_fst).prodMk (continuous_diracProba.comp continuous_snd))))
theorem translated_eq {μ:ShapeSpace}(h:μ.mass=1)(a:ℝ×ℝ):
    (translated μ a:Measure (ℝ×ℝ))=(μ:Measure (ℝ×ℝ)).map (fun x=>x-a):=by
  change Measure.map (fun q:(ℝ×ℝ)×(ℝ×ℝ)=>q.1-q.2) ((readProba μ:Measure (ℝ×ℝ)).prod (Measure.dirac a))=_
  rw [readProba_eq h,Measure.prod_dirac,Measure.map_map (g:=fun q:(ℝ×ℝ)×(ℝ×ℝ)=>q.1-q.2) (f:=fun x:ℝ×ℝ=>(x,a)) (measurable_fst.sub measurable_snd) (measurable_id.prodMk measurable_const)]
  rfl
def centeredShape (μ:ShapeSpace):ShapeSpace:=translated μ (barycenter μ)
set_option maxHeartbeats 600000 in
theorem measurable_centeredShape:Measurable centeredShape:=by
  let : SecondCountableTopologyEither ShapeSpace (ℝ×ℝ) := ⟨Or.inr inferInstance⟩
  have t:Measurable (fun q:ShapeSpace×(ℝ×ℝ)=>translated q.1 q.2):=continuous_translated.measurable
  change Measurable ((fun q:ShapeSpace×(ℝ×ℝ)=>translated q.1 q.2) ∘ (fun μ:ShapeSpace=>(μ,barycenter μ)))
  exact t.comp (measurable_id.prodMk measurable_barycenter)
#print axioms continuous_translated
#print axioms translated_eq
#print axioms measurable_centeredShape
end KiwiLean.R404.Triangular.Shape

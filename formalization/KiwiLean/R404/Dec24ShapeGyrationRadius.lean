import KiwiLean.R404.Dec24ShapeGyrationPositive
import KiwiLean.R404.Dec24ShapePhysicalSupport
import KiwiLean.R404.Dec24ShapeProbabilityNormalize
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! K1613, §5. The square of physical gyration is dominated by the
square of the enclosing physical radius, on the actual exact-mass
probability at its natural scale. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter MeasureTheory
open scoped ENNReal

theorem pairGyrationSq_le_radius {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (μ : Measure E) [IsProbabilityMeasure μ] {f : E → F} (hf : Measurable f)
    {r : ℝ} (hr : 0≤r) (support : ∀ᵐ x ∂μ, ‖f x‖≤r) :
    0≤pairGyrationSq μ f ∧ pairGyrationSq μ f≤2*r^2 := by
  have mp : MeasurableSet {p : E×E | ‖f p.1‖≤r ∧ ‖f p.2‖≤r} :=
    (measurableSet_le (hf.comp measurable_fst).norm measurable_const).inter
      (measurableSet_le (hf.comp measurable_snd).norm measurable_const)
  have pair : ∀ᵐ p : E×E ∂(μ.prod μ), ‖f p.1‖≤r ∧ ‖f p.2‖≤r :=
    (Measure.ae_prod_iff_ae_ae mp).mpr (support.mono (fun x hx => support.mono (fun y hy => ⟨hx,hy⟩)))
  have distBound : ∀ᵐ p : E×E ∂(μ.prod μ), dist (f p.1) (f p.2)^2≤4*r^2 := by
    filter_upwards [pair] with p hp
    obtain ⟨h₁,h₂⟩ := hp
    have H : dist (f p.1) (f p.2)≤2*r := by
      rw [dist_eq_norm]
      linarith [norm_sub_le (f p.1) (f p.2)]
    have hb := (sq_le_sq₀ dist_nonneg (show 0≤2*r by positivity)).mpr H
    nlinarith
  let g : E×E→ℝ := fun p => dist (f p.1) (f p.2)^2
  have gm : Measurable g := ((hf.comp measurable_fst).dist (hf.comp measurable_snd)).pow_const 2
  have gi : Integrable g (μ.prod μ) := Integrable.of_bound gm.aestronglyMeasurable (4*r^2) (by
    filter_upwards [distBound] with p hp
    change ‖dist (f p.1) (f p.2)^2‖≤4*r^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hp)
  have iBound : (∫ p, g p ∂(μ.prod μ))≤4*r^2 := by
    calc
      _ ≤ ∫ _p : E×E, 4*r^2 ∂(μ.prod μ) := integral_mono_ae gi (integrable_const _) distBound
      _ = _ := by simp
  unfold pairGyrationSq
  constructor
  · exact div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (by norm_num)
  · linarith

end KiwiLean.R404.Shape
namespace KiwiLean.R404.Triangular
open Set MeasureTheory
open scoped ENNReal

theorem exactShapeProbability_gyration_bound {n : ℕ} (hn : 0<n) {ω : Config}
    (hω : clusterVolume ω=(n:ℕ∞)) {K : ℝ} (hK : 0≤K)
    (hρ : clusterRadius ω≤ENNReal.ofReal (K*shapeNaturalScale n)) :
    Shape.pairGyrationSq (exactShapeProbability hn hω : Measure (ℝ×ℝ)) shapePhysicalChart≤8*K^2 := by
  have support := exactShapeEmpirical_ae_physical_ball (shapeNaturalScale_pos hn) hK hρ
  have hb := Shape.pairGyrationSq_le_radius
    (exactShapeProbability hn hω : Measure (ℝ×ℝ)) continuous_shapePhysicalChart.measurable
    (show 0≤2*K by positivity) support
  nlinarith [hb.2]

#print axioms exactShapeProbability_gyration_bound
end KiwiLean.R404.Triangular
end

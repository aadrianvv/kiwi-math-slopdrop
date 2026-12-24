import KiwiLean.R404.Dec24ShapeKernelFromPrinted
import KiwiLean.R404.Dec24ShapeNaturalProfilePackage

/-! K1613, the complete literal shape companion scope (A, B and §5).
All novel conclusions are joined to the original printed percolation
inputs, which remain explicit hypotheses rather than new axioms. The
leading scalar R404 theorem is supplied independently by its ranked
endpoint. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open TopologicalSpace GPSQuad Set Filter Function Metric MeasureTheory ProbabilityTheory OrdinaryArms DiskThreshold GPSMarks GPSPlane Clock
open scoped ENNReal NNReal Topology ContDiff BoundedContinuousFunction
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

def naturalKernel (Q : ShapeParameter→ProbabilityMeasure ShapeSpace) (z : ℝ) :
    ProbabilityMeasure ShapeSpace := Q (z,⟨1,by norm_num⟩)

structure ShapeCompanionScope (Q : ShapeParameter→ProbabilityMeasure ShapeSpace) : Prop where
  jointContinuous : Continuous Q
  actualMovingLaw : ∀ t, ∀ s : ShapeExactSequence t.1 t.2.val, Tendsto s.law atTop (𝓝 (Q t))
  actualSupportMassNonatomic : ∀ t, ∀ᵐ μ : ShapeSpace ∂(Q t:Measure ShapeSpace),
    μ.mass=Real.toNNReal t.2.val ∧ (∃ k : ℕ, μ (closedBall 0 (k:ℝ))ᶜ=0) ∧
      ∀ x, (μ:Measure (ℝ×ℝ)) {x}=0
  conditionalRadius : ∀ Λ u v : ℝ, 0≤Λ → 0<u → 0<v → CompactRadiusTail Λ u v
  natural : NaturalProfileConclusions (naturalKernel Q)

variable {Z T:Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]

theorem shape_companion_from_printed
    {ε ρ G B b c d C η A β : ℝ} {D : ℝ → Set Site} {free : Bool}
    (ep : 0<ε) (eh : ε<1/2)
    (family : ∀ e : ℝ, 0<e → e<1/2 → ∃ q g γ : ℝ, PublishedStrips e q g γ)
    (upper : PublishedUpperProduct ε ρ G free) (hG : 0<G)
    (decay : PublishedMinorityRectangle ε B b) (hB : 0<B) (hb : 0<b) (hρ : 0<ρ)
    (oneWord : PublishedOneWord) (hc : 0<c) (hd : 0<d)
    (circles : ∀ᶠ R in atTop, BoundaryCircle (D R) R C)
    (sharp4 : Sharp (fun R => annularWeight (D R)) c)
    (hη : 0<η) (disk : KiwiLean.R398.Arm.DiskPrefactor d η)
    (mixed : FixedCircleFourUpper D C) (nolin4 : PrintedNolinFour ε)
    {h:Z≃ₜBound} (path:Published98 h (fun n => Clock.weight (Clock.diskExit n)) T)
    (words : PublishedSixWordsAtOrigin ε free) (hA : 0≤A) (hβ : 0<β)
    (unit : ∀ a : ℝ, 0<a → a<1 → ∀ᶠ R : ℝ in atTop,
      (siteLaw KiwiLean.R398.Arm.critical).real (mixedRound R (scaledEquilateral R 0) a 1) ≤ A*a^(2+β)) :
    ∃ Q : ShapeParameter→ProbabilityMeasure ShapeSpace, ShapeCompanionScope Q := by
  obtain ⟨Q,cQ,common,good⟩ := exact_shape_kernel_from_printed ep eh family upper hG decay hB hb hρ
    oneWord hc hd circles sharp4 hη disk mixed nolin4 path words hA hβ unit
  have llt := scalar_llt_from_printed ep eh family upper hG decay hB hb hρ oneWord hc hd
    circles sharp4 hη disk mixed nolin4 path words hA hβ unit
  have tail (Λ u v : ℝ) (hΛ : 0≤Λ) (hu : 0<u) (hv : 0<v) : CompactRadiusTail Λ u v := by
    obtain ⟨Ctail,hCtail,T⟩ := conditional_radius_on_compacts_from_printed (Λ := Λ+1) (by linarith) hu hv
      ep eh family upper hG decay hB hb hρ oneWord hc hd circles sharp4 hη disk mixed nolin4 path words hA hβ unit
    refine ⟨Ctail,hCtail,?_⟩
    filter_upwards [T] with R hR p hp n hlo hhi K hK
    exact hR p (hp.trans (by linarith)) n hlo hhi K hK
  have natTail (Λ : ℝ) (hΛ : 0<Λ) : CompactRadiusTail Λ 1 1 := tail Λ 1 1 hΛ.le zero_lt_one zero_lt_one
  have atoms (t : ShapeParameter) : ∀ᵐ μ : ShapeSpace ∂(Q t:Measure ShapeSpace),
      ∀ x, (μ:Measure (ℝ×ℝ)) {x}=0 := (good t).mono fun _ hm => hm.2.2
  exact ⟨Q,⟨cQ,common,good,tail,natural_profile_from_shape_family llt natTail Q cQ common atoms⟩⟩

#print axioms shape_companion_from_printed
end KiwiLean.R404.Triangular.Shape
end

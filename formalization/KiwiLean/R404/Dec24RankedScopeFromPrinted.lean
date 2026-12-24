import KiwiLean.R404.Dec24ShapeCompanionFromPrinted
/-! Full ranked R404 scalar and K1613 shape scope, with the original
printed percolation inputs shared by both endpoints.  These external
theorems remain explicit assumptions, not axioms. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open TopologicalSpace GPSQuad Set Filter Function Metric MeasureTheory ProbabilityTheory OrdinaryArms DiskThreshold GPSMarks GPSPlane Clock
open scoped ENNReal NNReal Topology ContDiff BoundedContinuousFunction
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
variable {Z T:Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
theorem ranked_scope_from_printed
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
    (∃ (cV : ℝ) (F : ℕ → ℝ → ℝ), 0 < cV ∧ CriticalCumulativeLimit cV ∧
      (∀ c, CriticalCumulativeLimit c → c = cV) ∧
      (∀ j, Continuous (F j)) ∧ (∀ x, 0 < F 0 x) ∧
      (∀ x ≠ 0, ContDiffAt ℝ ∞ (F 0) x) ∧ F 0 0 = sizeExponent*cV ∧
      (∀ j (H : ℝ), 0 ≤ H → ∃ B ≥ 0, ∀ x, |F j x| ≤ B*(1+|x|)^(-H)) ∧
      (∀ j (H : ℝ), 0 ≤ H → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p : Set.Icc (0:ℝ) 1,
        (1+|cardinalityParameter n p|)^H *
          |scaledCardinalityDiff j n p-F j (cardinalityParameter n p)| ≤ ε) ∧
      (∀ H : ℝ, 0 ≤ H → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p : Set.Icc (0:ℝ) 1,
        (1+|cardinalityParameter n p|)^H *
          |(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))-F 0 (cardinalityParameter n p)| ≤ ε) ∧
      (∀ I : Set ℝ, IsCompact I → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p : Set.Icc (0:ℝ) 1,
        cardinalityParameter n p ∈ I →
          |(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))/F 0 (cardinalityParameter n p)-1| ≤ ε) ∧
      ∀ j x, F j x = iteratedDeriv j (fun v => v^(-(1+sizeExponent)) * F 0 (x*v^parameterExponent)) 1) ∧
      (∃ Q : ShapeParameter→ProbabilityMeasure ShapeSpace, ShapeCompanionScope Q) := by
  obtain ⟨q,g,γ,strips⟩:=family ε ep eh
  have cofinal (lam:ℝ)(P:Bool→NearCriticalSpatialPath lam)(L:ℝ):
      ∃K≥L,∀m:ℕ,0<m→∀y:Fin m→ℝ×ℝ,spatialInterior K y→SpatialEq6Inputs P K y:=
    cofinal_spatial_of_printed_plane P GPSArc.physical_interior_charts_from_schoenflies
      circles hc sharp4 mixed nolin4 path hd hη disk strips words hA hβ unit L
  exact ⟨nearCritical_profile_from_ordinary_sources ep eh family upper hG decay hB hb hρ
    oneWord hc hd circles sharp4.powerOrder (disk.limit hη) cofinal,
    shape_companion_from_printed ep eh family upper hG decay hB hb hρ oneWord hc hd circles sharp4 hη disk mixed nolin4 path words hA hβ unit⟩

#print axioms ranked_scope_from_printed
end KiwiLean.R404.Triangular.Shape
end

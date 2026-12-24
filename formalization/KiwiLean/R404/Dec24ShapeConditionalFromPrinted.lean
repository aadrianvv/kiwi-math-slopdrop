import KiwiLean.R404.Dec24ShapeConditionalPublished
import KiwiLean.R404.Dec24ShapeScalarFromRanked
import KiwiLean.R404.Dec24NearCriticalProfileFromOrdinary
import KiwiLean.R404.Dec24PrintedCofinalSource
import KiwiLean.R404.Dec23SchoenfliesRelativeAdapter
/-! K1613, Eq. (6), without a separate scalar local-limit or coarse-radius
assumption: the scalar denominator is the same actual R404 leading profile,
obtained from the printed Euclidean J1 path and finite ordinary arm laws. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open TopologicalSpace GPSQuad Set Filter Function Metric MeasureTheory ProbabilityTheory OrdinaryArms DiskThreshold GPSMarks GPSPlane Clock
open scoped ENNReal NNReal Topology ContDiff
variable {Z T:Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
theorem conditional_radius_on_compacts_from_printed
    {ε ρ G B b c d C η A β Λ u v : ℝ} {D : ℝ → Set Site} {free : Bool}
    (lp:0<Λ)(up:0<u)(vp:0<v)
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
    CompactRadiusTail Λ u v :=by
  obtain ⟨q,g,γ,strips⟩:=family ε ep eh
  have cofinal (lam:ℝ)(P:Bool→NearCriticalSpatialPath lam)(L:ℝ):
      ∃K≥L,∀m:ℕ,0<m→∀y:Fin m→ℝ×ℝ,spatialInterior K y→SpatialEq6Inputs P K y:=
    cofinal_spatial_of_printed_plane P GPSArc.physical_interior_charts_from_schoenflies
      circles hc sharp4 mixed nolin4 path hd hη disk strips words hA hβ unit L
  obtain ⟨_,F,_,_,_,cont,pos,_,_,_,_,weight,_,_⟩:=
    nearCritical_profile_from_ordinary_sources ep eh family upper hG decay hB hb hρ oneWord hc hd
      circles sharp4.powerOrder (disk.limit hη) cofinal
  exact compact_radius_from_published_and_scalar strips (length_amplification_from_strips family) oneWord
    lp hd up vp (center_from_physical_annuli (disk_domains_of_boundary_circles circles) hc sharp4).powerOrder
      (disk.limit hη) (scalar_of_ranked_leading cont pos weight)
#print axioms conditional_radius_on_compacts_from_printed
end KiwiLean.R404.Triangular.Shape

import KiwiLean.R404.Dec24ShapeTrueMarkedRatios
import KiwiLean.R404.Dec24ShapeConditionalFromPrinted
import KiwiLean.R398.CrosscutSeparation
/-! Exact conditional mixed moments under the original printed inputs.
All finite tuple counts and all moving raw bias and positive mass sequences.
The cited percolation inputs are explicit; no marked conditional law is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open TopologicalSpace GPSQuad Set Filter Function Metric MeasureTheory ProbabilityTheory OrdinaryArms DiskThreshold GPSMarks GPSPlane Clock RectangleCrossing
open scoped ENNReal NNReal Topology ContDiff BoundedContinuousFunction
variable {Z T:Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
theorem marked_exact_ratios_from_printed
    {ε ρ G B b c d C η A β lam v : ℝ} {D : ℝ → Set Site} {free : Bool}
    (vp:0<v)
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
      (siteLaw KiwiLean.R398.Arm.critical).real (mixedRound R (scaledEquilateral R 0) a 1) ≤ A*a^(2+β))
    {m:ℕ} (φ:Fin m→(ℝ×ℝ)→ᵇℝ≥0) (comp:∀i,HasCompactSupport (φ i)) :
    ∃A:ℝ,∀s:ShapeExactSequence lam v,
      Tendsto (fun i=>markedAtom φ (s.p i) (s.R i) (s.n i)/fullVolumeMass (s.p i) (s.n i)) atTop (𝓝 A) := by
  obtain ⟨q,g,γ,strips⟩:=family ε ep eh
  have cofinal (lam:ℝ)(P:Bool→NearCriticalSpatialPath lam)(L:ℝ):
      ∃K≥L,∀m:ℕ,0<m→∀y:Fin m→ℝ×ℝ,spatialInterior K y→SpatialEq6Inputs P K y:=
    cofinal_spatial_of_printed_plane P GPSArc.physical_interior_charts_from_schoenflies
      circles hc sharp4 mixed nolin4 path hd hη disk strips words hA hβ unit L
  obtain ⟨_,F,_,_,_,cont,pos,_,_,_,_,weight,_,_⟩:=
    nearCritical_profile_from_ordinary_sources ep eh family upper hG decay hB hb hρ oneWord hc hd
      circles sharp4.powerOrder (disk.limit hη) cofinal
  obtain ⟨_,_,radius,fisher⟩:=ordinary_suppliers_from_nolin ep eh family upper hG decay hB hb hρ
    oneWord hc hd circles sharp4.powerOrder (disk.limit hη)
  have sides (s:ℕ)(hs:0<s) : CrosscutTwoSides s := fun r=>⟨(r.trace_subset_both_closures hs).1,
    (r.trace_subset_both_closures hs).2,r.upper_lower_disjoint⟩
  apply marked_exact_ratios_from_ordinary (scalar_of_ranked_leading cont pos weight) vp sides (fisher lam) _ φ comp
  intro P
  obtain ⟨A₁,B₁,c₁,hA₁,hB₁,hc₁,rad⟩:=radius
  refine ⟨_,spatialFiniteTailBound_of_published_inputs P hA₁ hB₁ hc₁ (fun j=>Eventually.of_forall (fun R=>rad ((P j).p R))),?_,
    fun j=>windowShellEstimates_from_ordinary (P j) (fisher lam (P j))⟩
  intro L
  obtain ⟨K,hK,eq⟩:=cofinal lam P L
  exact ⟨K,hK,goodSpatialCutoff_of_eq6 strips (length_amplification_from_strips family) oneWord hd
    (center_from_physical_annuli (disk_domains_of_boundary_circles circles) hc sharp4).powerOrder
    (disk.limit hη) P K eq⟩
#print axioms marked_exact_ratios_from_printed
end KiwiLean.R404.Triangular.Shape
end

import KiwiLean.R404.Dec24PublishedOrdinarySuppliers
import KiwiLean.R404.Dec24JointSpatialFromOrdinary
import KiwiLean.R404.Dec24PublishedCanonicalProvider
import KiwiLean.R404.TriangularDerivedCriticalTail

/-! Literal ranked conclusion from the precise ordinary published inputs
and cofinal spatial Eq(6) geometric interfaces. No Fourier, rectangle, finite
tail, critical cumulative, or positive-record input is postulated separately. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory OrdinaryArms Clock
open scoped ENNReal Topology ContDiff

theorem nearCritical_profile_from_ordinary_sources
    {ε ρ G B b c d C : ℝ} {D : ℝ → Set Site} {free : Bool}
    (ep : 0<ε) (eh : ε<1/2)
    (family : ∀ e : ℝ, 0<e → e<1/2 → ∃ q g η : ℝ, PublishedStrips e q g η)
    (upper : PublishedUpperProduct ε ρ G free) (hG : 0<G)
    (decay : PublishedMinorityRectangle ε B b) (hB : 0<B) (hb : 0<b) (hρ : 0<ρ)
    (oneWord : PublishedOneWord) (hc : 0<c) (hd : 0<d)
    (circles : ∀ᶠ R in atTop, BoundaryCircle (D R) R C)
    (sharp4 : PowerOrder (fun R => annularWeight (D R)) c)
    (sharp1 : Tendsto (fun r : ℝ => r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d))
    (cofinal : ∀ (lam : ℝ) (paths : Bool → NearCriticalSpatialPath lam),
      ∀ L : ℝ, ∃ K ≥ L, ∀ (m : ℕ), 0<m → ∀ y : Fin m → ℝ×ℝ,
        spatialInterior K y → SpatialEq6Inputs paths K y) :
    ∃ (cV : ℝ) (F : ℕ → ℝ → ℝ), 0 < cV ∧ CriticalCumulativeLimit cV ∧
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
      ∀ j x, F j x = iteratedDeriv j (fun v => v^(-(1+sizeExponent)) * F 0 (x*v^parameterExponent)) 1 := by
  obtain ⟨rectangles,fourier,radius,fisher⟩ :=
    ordinary_suppliers_from_nolin ep eh family upper hG decay hB hb hρ
      oneWord hc hd circles sharp4 sharp1
  obtain ⟨q,g,η,P⟩ := family ε ep eh
  have amp := length_amplification_from_strips family
  have arm4 := center_from_physical_order (disk_domains_of_boundary_circles circles) hc sharp4
  have good : ∀ (lam : ℝ) (paths : Bool → NearCriticalSpatialPath lam),
      ∀ L : ℝ, ∃ K≥L, GoodSpatialCutoff paths K := by
    intro lam paths L
    obtain ⟨K,hK,Eq6⟩ := cofinal lam paths L
    exact ⟨K,hK,goodSpatialCutoff_of_eq6 P amp oneWord hd arm4 sharp1 paths K Eq6⟩
  have spatial := jointSpatialFourier_of_ordinary radius good fisher
  exact nearCritical_profile_with_derived_critical_tail spatial fourier rectangles
    (positive_records_from_nolin P amp oneWord hd arm4 sharp1)

#print axioms nearCritical_profile_from_ordinary_sources
end KiwiLean.R404.Triangular
end

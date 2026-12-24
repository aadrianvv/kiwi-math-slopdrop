import KiwiLean.R404.Dec24PublishedReferenceProvider
import KiwiLean.R404.Dec24OrdinaryFisherProvider
import KiwiLean.R404.Dec24NativeFisherSuppliers
import KiwiLean.R404.Dec24FiniteRadiusFromCritical
import KiwiLean.R404.Dec24SpatialBiasBound

/-! The ordinary published percolation estimates suffice for the
reference rectangles, both reference Fourier estimates, arbitrary
compact-window Fourier estimates and the uniform finite-radius bound.
No new probabilistic limit is assumed in this assembly. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory OrdinaryArms Clock
open scoped ENNReal Topology

theorem ordinary_suppliers_from_nolin {ε ρ G B b c d C : ℝ} {D : ℝ → Set Site} {free : Bool}
    (ep : 0<ε) (eh : ε<1/2)
    (family : ∀ e : ℝ, 0<e → e<1/2 → ∃ q g η : ℝ, PublishedStrips e q g η)
    (upper : PublishedUpperProduct ε ρ G free) (hG : 0<G)
    (decay : PublishedMinorityRectangle ε B b) (hB : 0<B) (hb : 0<b) (hρ : 0<ρ)
    (oneWord : PublishedOneWord) (hc : 0<c) (hd : 0<d)
    (circles : ∀ᶠ R in atTop, BoundaryCircle (D R) R C)
    (sharp4 : PowerOrder (fun R => annularWeight (D R)) c)
    (sharp1 : Tendsto (fun r : ℝ => r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d)) :
    ReferenceRectangleInputs ∧ ReferenceFourierInputs ∧
      (∃ A B c : ℝ, 0≤A ∧ 0≤B ∧ 0<c ∧
        ∀ p : Set.Icc (0:ℝ) 1, FiniteRadiusPowerInputs p A B c) ∧
      (∀ lam (P : NearCriticalSpatialPath lam), UniformOrdinaryFisher P.p) := by
  have H := reference_rectangles_from_ordinary_sources ep eh family upper hG decay hB hb hρ
    oneWord hc hd circles sharp4 sharp1
  obtain ⟨q,g,η,P⟩ := family ε ep eh
  have amp := length_amplification_from_strips family
  have arm4 := center_from_physical_order (disk_domains_of_boundary_circles circles) hc sharp4
  refine ⟨H,?_,finiteRadiusPowerInputs_of_disk_limit H hd sharp1,?_⟩
  · apply referenceFourier_from_ordinary
    intro s hs
    exact uniform_ordinary_fisher_from_nolin P amp oneWord one_pos hd arm4 sharp1
      (nearCriticalProbability s) (reference_smallBias hs)
  · intro lam path
    have hΛ : 0 < |lam| + 1 := by positivity
    exact uniform_ordinary_fisher_from_nolin P amp oneWord hΛ hd arm4 sharp1 path.p path.smallBias

#print axioms ordinary_suppliers_from_nolin
end KiwiLean.R404.Triangular
end

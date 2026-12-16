import KiwiLean.R404.TriangularReservoirLargeCrossings
import KiwiLean.R404.TriangularSkeletonDrop

/-! Any finite family of concrete increasing cylinder events which witnesses
the annular circuits, core arm counts and connecting crossings supplies a
uniform upper-tail lower bound for the actual forced reservoir law. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Finset
open scoped ENNReal BigOperators

namespace KiwiLean.R404.Triangular
namespace ReservoirGeometry

variable {ι J : Type*} (G : ReservoirGeometry ι)

theorem outer_wiredMass_large_tail_of_grid_tests {m t l : ℕ} (ht : 20 ≤ t) (o : Site)
    {i : ι} (hFin : (G.interior i).Finite) (hScale : 100*(m+1)*t ≤ l)
    (hCover : boxAround o (l/10) ⊆ G.interior i)
    (A : Fin (m+1) × Fin (m+1) → Finset Site) (u : ℕ)
    (hCores : ∀ a, (A a : Set Site) ⊆ boxAround (translatedReservoirArrayCenter o t a) (t/20))
    (p : Set.Icc (0:ℝ) 1) (f : J → SupportedColorTest) (S : Finset J)
    (hInc : ∀ j, IncreasingColors (f j).event) {ρ B : ℝ} (hρ : 0 ≤ ρ)
    (hTest : ∀ j ∈ S, ρ ≤ (siteLaw p).real (f j).event)
    (hTarget : B*(l:ℝ)^volumeExponent ≤ (((m+1)^2*u:ℕ):ℝ))
    (hJoint : ∀ ω ∈ (SupportedColorTest.allOf f S).event,
      (∀ a, u ≤ fullPlaneArmCount (A a) (3*t) ω) ∧
      (∃ x ∈ boxAround (translatedReservoirArrayCenter (m := m+1) o t (0,0)) (t/4),
         ∃ y ∉ G.interior i, Walk (openSites ω) x y) ∧
      (∀ j k : Fin (m+1) × Fin (m+1), reservoirArrayStep j k →
        ∃ x ∈ boxAround (translatedReservoirArrayCenter o t j) (t/4),
        ∃ y ∈ boxAround (translatedReservoirArrayCenter o t k) (t/4),
          Walk (openSites ω ∩ G.interior i) x y) ∧
      (∀ a : Fin (m+1) × Fin (m+1), ∃ C : AnnularCandidate (translatedReservoirArrayCenter o t a) t,
        C.boundary ⊆ openSites ω)) :
    ρ^S.card ≤ (G.wiredMassLaw i p).real {n | B*(l:ℝ)^volumeExponent ≤ (n:ℝ)} := by
  classical
  have : Finite (G.interior i) := hFin.to_subtype
  let W : Set ℕ := {n | B*(l:ℝ)^volumeExponent ≤ (n:ℝ)}
  have hw : MeasurableSet W := (to_countable W).measurableSet
  have hWb : MeasurableSet (G.wiredMass i ⁻¹' W) := hw.preimage (measurable_of_countable _)
  have hc : ρ^S.card ≤ (∏ j ∈ S, (siteLaw p).real (f j).event) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hρ) hTest
  refine (hc.trans (SupportedColorTest.allOf_probability_ge_prod_increasing p f hInc S)).trans ?_
  change (siteLaw p).real (SupportedColorTest.allOf f S).event ≤ (G.wiredMassLaw i p).real W
  rw [wiredMassLaw,map_measureReal_apply (measurable_of_countable _) hw,
      ← (G.measurePreserving_restrictBits i p).map_eq,
      map_measureReal_apply (G.measurePreserving_restrictBits i p).measurable hWb]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  obtain ⟨haar,hs,hb,hex⟩ := hJoint ω hω
  choose C hC using hex
  have H := G.outer_wiredMass_ge_of_inner_grid_crossings ht o hFin hScale hCover
    C A u hCores hC hs hb haar
  exact hTarget.trans (by exact_mod_cast H)

#print axioms outer_wiredMass_large_tail_of_grid_tests

end ReservoirGeometry
end KiwiLean.R404.Triangular

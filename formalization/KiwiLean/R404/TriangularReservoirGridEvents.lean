import KiwiLean.R404.TriangularReservoirCylinderTests

/-! Literal finite tests used for the positive large-reservoir tail:
one circuit and one arm count per array box, one core-to-core walk per
neighbor link, and one core-to-exterior walk. Their probabilities are
supplied as the ordinary finite crossing and arm moment statements. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Finset
open scoped ENNReal BigOperators

namespace KiwiLean.R404.Triangular

abbrev ReservoirGridIndex (m : ℕ) := Fin (m+1) × Fin (m+1)
abbrev ReservoirGridEdge (m : ℕ) :=
  {e : ReservoirGridIndex m × ReservoirGridIndex m // reservoirArrayStep e.1 e.2}
abbrev ReservoirGridTest (m : ℕ) :=
  Sum (Sum (ReservoirGridIndex m) (ReservoirGridIndex m)) (Option (ReservoirGridEdge m))

instance (m : ℕ) : Fintype (ReservoirGridEdge m) := Fintype.ofFinite _

def ReservoirGridTest.test {m : ℕ} (o : Site) (t u : ℕ)
    (A : ReservoirGridIndex m → Finset Site)
    (initialRegion : Finset Site) (outerInterior : Set Site)
    (bridgeRegion : ReservoirGridEdge m → Finset Site) :
    ReservoirGridTest m → SupportedColorTest
  | .inl (.inl a) => SupportedColorTest.annularOpenTest (translatedReservoirArrayCenter o t a) t
  | .inl (.inr a) => SupportedColorTest.armCountTest (A a) (3*t) u
  | .inr none => SupportedColorTest.openWalkTest initialRegion
      (boxAround (translatedReservoirArrayCenter (m := m+1) o t (0,0)) (t/4)) outerInteriorᶜ
  | .inr (some e) => SupportedColorTest.openWalkTest (bridgeRegion e)
      (boxAround (translatedReservoirArrayCenter o t e.val.1) (t/4))
      (boxAround (translatedReservoirArrayCenter o t e.val.2) (t/4))

theorem ReservoirGridTest.test_increasing {m : ℕ} (o : Site) (t u : ℕ)
    (A : ReservoirGridIndex m → Finset Site)
    (initialRegion : Finset Site) (outerInterior : Set Site)
    (bridgeRegion : ReservoirGridEdge m → Finset Site) (j : ReservoirGridTest m) :
    IncreasingColors (ReservoirGridTest.test o t u A initialRegion outerInterior bridgeRegion j).event := by
  rcases j with (a | a) | (_ | e)
  · exact SupportedColorTest.annularOpenTest_increasing _ _
  · exact SupportedColorTest.armCountTest_increasing _ _ _
  · exact SupportedColorTest.openWalkTest_increasing _ _ _
  · exact SupportedColorTest.openWalkTest_increasing _ _ _

namespace ReservoirGeometry

variable {ι : Type*} (G : ReservoirGeometry ι)

theorem outer_wiredMass_large_tail_of_literal_grid {m t l : ℕ} (ht : 20 ≤ t) (o : Site)
    {i : ι} (hFin : (G.interior i).Finite) (hScale : 100*(m+1)*t ≤ l)
    (hCover : boxAround o (l/10) ⊆ G.interior i)
    (A : ReservoirGridIndex m → Finset Site) (u : ℕ)
    (hCores : ∀ a, (A a : Set Site) ⊆ boxAround (translatedReservoirArrayCenter o t a) (t/20))
    (p : Set.Icc (0:ℝ) 1) (initialRegion : Finset Site)
    (bridgeRegion : ReservoirGridEdge m → Finset Site)
    (hBridgeRegion : ∀ e, (bridgeRegion e : Set Site) ⊆ G.interior i)
    {ρ B : ℝ} (hρ : 0 ≤ ρ)
    (hTest : ∀ j, ρ ≤ (siteLaw p).real
      (ReservoirGridTest.test o t u A initialRegion (G.interior i) bridgeRegion j).event)
    (hTarget : B*(l:ℝ)^volumeExponent ≤ (((m+1)^2*u:ℕ):ℝ)) :
    ρ^(Fintype.card (ReservoirGridTest m)) ≤
      (G.wiredMassLaw i p).real {n | B*(l:ℝ)^volumeExponent ≤ (n:ℝ)} := by
  let f := ReservoirGridTest.test o t u A initialRegion (G.interior i) bridgeRegion
  rw [← Finset.card_univ]
  refine G.outer_wiredMass_large_tail_of_grid_tests ht o hFin hScale hCover A u hCores p
    f Finset.univ (fun j => ReservoirGridTest.test_increasing o t u A initialRegion (G.interior i) bridgeRegion j) hρ (fun j _ => hTest j) hTarget ?_
  intro ω hω
  have H (j : ReservoirGridTest m) : ω ∈ (f j).event :=
    mem_iInter.mp (mem_iInter.mp hω j) (Finset.mem_univ _)
  refine ⟨fun a => H (.inl (.inr a)),?_,?_,fun a => H (.inl (.inl a))⟩
  · obtain ⟨x,hx,y,hy,hw⟩ := H (.inr none)
    exact ⟨x,hx,y,hy,hw.mono Set.inter_subset_left⟩
  · intro j k hstep
    let e : ReservoirGridEdge m := ⟨(j,k),hstep⟩
    obtain ⟨x,hx,y,hy,hw⟩ := H (.inr (some e))
    have Hsub : openSites ω ∩ (bridgeRegion e : Set Site) ⊆ openSites ω ∩ G.interior i :=
      fun z hz => ⟨hz.1,hBridgeRegion e hz.2⟩
    exact ⟨x,hx,y,hy,hw.mono Hsub⟩

#print axioms outer_wiredMass_large_tail_of_literal_grid
end ReservoirGeometry
end KiwiLean.R404.Triangular

import KiwiLean.R404.TriangularFixedCircuitTranslatedLaw
import KiwiLean.R404.TriangularReservoirLargeGridChoice

/-! Literal §7(i): the large mass is the original unshifted strict
interior count. The box-grid size and positive probability do not
depend on the enclosing outer circuit. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Finset
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

theorem exists_fixedInterior_large_mass_choose_grid_first {K k : ℝ} (hK : 0 ≤ K) (hk : 0 < k) (B : ℝ) :
    ∃ m : ℕ, ∀ {cCross : ℝ}, 0 < cCross → ∃ c : ℝ, 0 < c ∧
      ∀ l ≥ 4000*(m+1), ∀ (C : AnnularCandidate 0 l) {seed : Site}, seed ∈ C.boundary →
        ∀ (p : Set.Icc (0:ℝ) 1) (z : Site) (h0 : 0 ∉ boxAround z l),
        let G := C.translatedSingleGeometry z h0
        let t := ⌊(l:ℝ)/(100*((m+1:ℕ):ℝ))⌋₊
        (∀ (x : Site) (L : ℕ), 0 < L → L ≤ 3*t →
          (siteLaw p).real (fullPlaneArm x L) ≤ K * (L : ℝ)^(-armExponent)) →
        (∀ x : Site, k * ((3*t : ℕ) : ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm x (3*t))) →
        (∀ a : ReservoirGridIndex m,
          cCross ≤ (siteLaw p).real (SupportedColorTest.annularOpenTest
            (translatedReservoirArrayCenter z t a) t).event) →
        ∀ (I : Finset Site) (S : ReservoirGridEdge m → Finset Site),
        (∀ e, (S e : Set Site) ⊆ G.interior ()) →
        cCross ≤ (siteLaw p).real (SupportedColorTest.openWalkTest I
          (boxAround (translatedReservoirArrayCenter (m := m+1) z t (0,0)) (t/4))
          (G.interior ())ᶜ).event →
        (∀ e : ReservoirGridEdge m,
          cCross ≤ (siteLaw p).real (SupportedColorTest.openWalkTest (S e)
            (boxAround (translatedReservoirArrayCenter z t e.val.1) (t/4))
            (boxAround (translatedReservoirArrayCenter z t e.val.2) (t/4))).event) →
        c ≤ (siteLaw p).real {ω | B*(l:ℝ)^volumeExponent ≤ (C.fixedInteriorCount seed ω : ℝ)} := by
  obtain ⟨m,Hm⟩ := ReservoirGeometry.large_mass_choose_grid_first hK hk B
  refine ⟨m,?_⟩
  intro cCross hc
  obtain ⟨c,hc',H⟩ := Hm hc
  refine ⟨c,hc',?_⟩
  intro l hl C seed hs p z h0 G t hUpper hLower hCircuit I S hBridge hStart hLinks
  have hf : (G.interior ()).Finite := (finite_boxAround z l).subset
    (C.translatedInterior_subset_box z)
  have hl' : 20 ≤ l := (show 20 ≤ 4000*(m+1) by omega).trans hl
  have hbox : boxAround z (l/10) ⊆ G.interior () :=
    fun x hx => C.box_subset_translatedInterior hl' ((show latticeDist z x ≤ l/10 from hx).trans (by omega))
  have hTail := H G () hf l hl p z hbox hUpper hLower hCircuit I S hBridge hStart hLinks
  rw [← C.fixedInteriorCount_law_eq_wiredMassLaw h0 hs p, map_measureReal_apply
    (C.measurable_fixedInteriorCount seed) ((to_countable _).measurableSet)] at hTail
  exact hTail

#print axioms exists_fixedInterior_large_mass_choose_grid_first
end KiwiLean.R404.Triangular

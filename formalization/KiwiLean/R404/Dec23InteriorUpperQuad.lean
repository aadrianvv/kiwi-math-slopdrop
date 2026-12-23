import KiwiLean.R404.Dec23InteriorUnitQuad

/-! R404 actual pair-test reduction with only the accessible INTERIOR subarc chart.
No arbitrary global endpoint straightening is assumed. The local mathematical
steps are the unchanged physical shortcut and probability arguments. -/
noncomputable section
open Set Filter Function SimpleGraph MeasureTheory ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction Topology symmDiff
namespace KiwiLean.R404.Triangular

theorem ShortcutQuadTopology.exists_upper_shortcut_good_events_of_unit_interior
    {State : Type*} [TopologicalSpace State] (D : ShortcutQuadTopology State)
    (straighten : GPSArc.InteriorArcCharts PhysicalPlane)
    (p : ℝ → Set.Icc (0 : ℝ) 1) {W Wguard γ q C β ε : ℝ}
    (hW : 0 < W) (hWguard : W < Wguard) (hγ : 0 < γ) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hC : 0 ≤ C) (hβ : 0 < β) (hε : 0 < ε) (raw : ShortcutUnitPublishedInputs p q C β)
    {A B : Set PhysicalPlane} (hA : IsClosed A) (hB : IsClosed B)
    (hGap : ∀ u ∈ A, ∀ v ∈ B, 6*γ < dist u v) :
    ∃ (bad : ℝ → Set Config) (R₀ : ℝ), 0 < R₀ ∧
      (∀ R ≥ R₀, (siteLaw (p R)).real (bad R) ≤ ε) ∧
      ∀ (R : ℕ → ℝ) (ω : ℕ → Config) (F : ℕ → State) (k : State),
        Tendsto R atTop atTop → Tendsto F atTop (𝓝 k) →
        (∀ n, D.realizes (F n) (R n) (ω n)) →
        ¬D.hits (shortcutTargetEnlargement A (5*γ)) (shortcutTargetEnlargement B (5*γ)) k →
        ∀ᶠ n in atTop, boundedShortcutConnection (R n) W A B (ω n) → ω n ∈ bad (R n) := by
  obtain ⟨bad,R₀,hR₀,hBad,hGood⟩ := exists_equilateral_quad_good_events_of_unit_interior straighten p hW hWguard hγ
    hq hq₁ hC hβ hε raw hA hB hGap
  refine ⟨bad,R₀,hR₀,hBad,?_⟩
  intro R ω F k hR hF hModel hNo
  by_contra hn
  have hn' : ∃ᶠ n in atTop, boundedShortcutConnection (R n) W A B (ω n) ∧ ω n ∉ bad (R n) :=
    (not_eventually.mp hn).mono (by intro n h; push Not at h; exact h)
  have hFreq := hn'.and_eventually ((tendsto_atTop.1 hR) R₀)
  obtain ⟨ψ,hψ,hψAll⟩ := extraction_of_frequently_atTop hFreq
  have hPath (m : ℕ) := (hψAll m).1.1
  choose x y hx hy hw using hPath
  obtain ⟨Q,φ,hφ,hQA,hQB,hQ⟩ := hGood (R ∘ ψ) (ω ∘ ψ) x y (hR.comp hψ.tendsto_atTop)
    (fun m => (hψAll m).2) (fun m => (hψAll m).1.2) hx hy hw
  have hQL : Q ∈ D.crossed k := (D.fixedClosed Q).mem_of_tendsto
    (hF.comp ((hψ.comp hφ).tendsto_atTop)) (hQ.mono (fun m hm => (hModel (ψ (φ m)) Q).mpr hm))
  exact hNo ⟨Q,hQL,hQA,hQB⟩

#print axioms ShortcutQuadTopology.exists_upper_shortcut_good_events_of_unit_interior
end KiwiLean.R404.Triangular

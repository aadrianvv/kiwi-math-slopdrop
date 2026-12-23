import KiwiLean.R404.Dec23InteriorUpperQuad

/-! R404 actual pair-test reduction with only the accessible INTERIOR subarc chart.
No arbitrary global endpoint straightening is assumed. The local mathematical
steps are the unchanged physical shortcut and probability arguments. -/
noncomputable section
open Set Filter Function SimpleGraph MeasureTheory ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction Topology symmDiff
namespace KiwiLean.R404.Triangular

theorem ShortcutQuadCoupling.eventually_disagreement_le_of_unit_interior
    {X State : Type*} [MeasurableSpace X] [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {μ : Measure X} [IsFiniteMeasure μ] {D : ShortcutQuadTopology State}
    {R : ℕ → ℝ} {p : ℝ → Set.Icc (0 : ℝ) 1}
    (K : ShortcutQuadCoupling μ D R p) (hR₀ : ∀ n, 0 < R n) (hR : Tendsto R atTop atTop)
    (straighten : GPSArc.InteriorArcCharts PhysicalPlane)
    {W Wguard γ q C β ε outside η : ℝ} (hW : 0 < W) (hWguard : W < Wguard)
    (hγ : 0 < γ) (hq : 0 < q) (hq₁ : q ≤ 1) (hC : 0 ≤ C) (hβ : 0 < β) (hε : 0 < ε)
    (raw : ShortcutUnitPublishedInputs p q C β)
    {A B : Set PhysicalPlane} (hA : IsClosed A) (hB : IsClosed B)
    (hGap : ∀ u ∈ A, ∀ v ∈ B, 6*γ < dist u v)
    (hOutside : ∀ᶠ n in atTop, μ.real (K.connectionEvent A B n \ K.boundedConnectionEvent W A B n) ≤ outside)
    (hη : 0 < η) :
    ∀ᶠ n in atTop, μ.real (K.connectionEvent A B n ∆ K.limitEvent (interior A) (interior B)) ≤
      ε+outside+μ.real (K.limitEvent (shortcutTargetEnlargement A (5*γ)) (shortcutTargetEnlargement B (5*γ)) \
        K.limitEvent (interior A) (interior B))+η := by
  obtain ⟨bad,T,_,hBad,hUpper⟩ := D.exists_upper_shortcut_good_events_of_unit_interior straighten p hW hWguard hγ
    hq hq₁ hC hβ hε raw hA hB hGap
  let U := shortcutTargetEnlargement A (5*γ)
  let V := shortcutTargetEnlargement B (5*γ)
  let Bad (n : ℕ) := K.config n ⁻¹' toMeasurable (siteLaw (p (R n))) (bad (R n))
  have hM (n : ℕ) : MeasurableSet (Bad n) :=
    (measurableSet_toMeasurable _ _).preimage (K.law n).measurable
  have hBad' : ∀ᶠ n in atTop, μ.real (Bad n) ≤ ε := by
    filter_upwards [(tendsto_atTop.1 hR) T] with n hn
    dsimp only [Bad]
    rw [← map_measureReal_apply (K.law n).measurable (measurableSet_toMeasurable _ _),
      (K.law n).map_eq,measureReal_def,measure_toMeasurable,← measureReal_def]
    exact hBad _ hn
  refine eventually_measureReal_symmDiff_le_of_pathwise_comparison μ (K.connectionEvent A B)
    (K.boundedConnectionEvent W A B) Bad (K.limitEvent (interior A) (interior B)) (K.limitEvent U V)
    (fun n => (measurableSet_shortcutConnection (R n) A B).preimage (K.law n).measurable)
    (fun n => (measurableSet_boundedShortcutConnection (hR₀ n) W A B).preimage (K.law n).measurable)
    hM (K.measurableSet_limitEvent isOpen_interior isOpen_interior)
    (K.measurableSet_limitEvent (isOpen_shortcutTargetEnlargement _ _) (isOpen_shortcutTargetEnlargement _ _))
    hBad' hOutside ?_ ?_ hη
  · filter_upwards [K.converges] with x hx
    by_cases hHit : x ∈ K.limitEvent (interior A) (interior B)
    · exact (D.eventually_connection_of_limit_hit hR hx (fun n => K.realizes n x) hHit).mono (fun _ H _ => H)
    · exact Eventually.of_forall (fun _ H => (hHit H).elim)
  · filter_upwards [K.converges] with x hx
    by_cases hHit : x ∈ K.limitEvent U V
    · exact Eventually.of_forall (fun _ _ => Or.inl hHit)
    · exact (hUpper R (fun n => K.config n x) (fun n => K.samples n x) (K.limit x) hR hx
        (fun n => K.realizes n x) hHit).mono
        (fun n H hF => Or.inr (subset_toMeasurable _ _ (H hF)))

#print axioms ShortcutQuadCoupling.eventually_disagreement_le_of_unit_interior
end KiwiLean.R404.Triangular

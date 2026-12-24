import KiwiLean.R404.TriangularShortcutUnitScales
import KiwiLean.R404.TriangularShortcutQuadComparison

/-! R404 SHORTCUTS §§3–5: the complete fixed-quad and finite-measure
interfaces under unit-scale ordinary RSW/BK/six-arm inputs. These are
the localized versions needed for nonzero near-critical parameters. -/

noncomputable section

open Set Filter Function SimpleGraph MeasureTheory ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction Topology symmDiff

namespace KiwiLean.R404.Triangular

theorem exists_equilateral_compact_good_events_of_unit
    (p : ℝ → Set.Icc (0 : ℝ) 1) {W Wguard γ q C β ε : ℝ}
    (hW : 0 < W) (hWguard : W < Wguard) (hγ : 0 < γ) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hC : 0 ≤ C) (hβ : 0 < β) (hε : 0 < ε) (raw : ShortcutUnitPublishedInputs p q C β) :
    ∃ (bad : ℝ → Set Config) (R₀ : ℝ) (J : ℝ → ℕ) (N : ℕ → ℕ), 0 < R₀ ∧
      (∀ R ≥ R₀, (siteLaw (p R)).real (bad R) ≤ ε) ∧ Tendsto J atTop atTop ∧
      ∀ (R : ℕ → ℝ) (ω : ℕ → Config) (x y : ℕ → Site),
        Tendsto R atTop atTop → (∀ m, R₀ ≤ R m) → (∀ m, ω m ∉ bad (R m)) →
        (∀ m, ∃ w : latticeWalkGraph.Walk (x m) (y m), w.IsPath ∧
          ∀ z ∈ w.support, z ∈ openSites (ω m) ∧ ‖scaledEquilateral (R m) z‖ ≤ W) →
        ∃ v : ∀ m, latticeWalkGraph.Walk (x m) (y m),
          (∀ m, (v m).IsPath ∧
            ∀ z ∈ (v m).support, z ∈ openSites (ω m) ∧ ‖scaledEquilateral (R m) z‖ ≤ Wguard) ∧
          Nonempty (EquilateralShortcutLimit R x y v (J ∘ R) shortcutDyadicMarkScale N Wguard γ) := by
  let a := shortcutDyadicMarkScale
  let e (j : ℕ) := ε/2/2^j
  have ha (j : ℕ) : 0 < a j := by dsimp [a,shortcutDyadicMarkScale]; positivity
  have ha₁ (j : ℕ) : a j ≤ 1 := by
    have H : (1/2 : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    change (1/2 : ℝ)^j/16 ≤ 1
    linarith only [H]
  have he (j : ℕ) : 0 < e j := by dsimp [e]; positivity
  have hA : Tendsto a atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (1/2 : ℝ)^n/16) atTop (𝓝 0)
    simpa only [zero_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)).div_const 16
  have hSum : HasSum e ε := hasSum_geometric_two' ε
  obtain ⟨s,J,hs,hJ,hDone⟩ := late_equilateral_paths_have_relaxed_shortcuts_of_unit p hW hWguard hγ hq hq₁
    hC hβ raw a e ha ha₁ he hSum.summable hSum.tsum_eq.le
  let bad (R : ℝ) := ⋃ j : Fin (J R), shortcutScaleFailure R Wguard γ (s j.val)
  obtain ⟨R₁,hR₁⟩ := eventually_atTop.1 hDone
  let R₀ := max R₁ 1
  have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBonus (R : ℝ) (h : R₀ ≤ R) := hR₁ R ((le_max_left _ _).trans h)
  refine ⟨bad,R₀,J,fun j => (s j).cap,hR₀,fun R h => (hBonus R h).1,hJ,?_⟩
  intro R ω x y hR hPos hGood hPath
  choose w hw hOpen using hPath
  have hV (m : ℕ) := (hBonus (R m) (hPos m)).2 (ω m) (hGood m) (x m) (y m) (w m) (hw m) (hOpen m)
  choose v hv hVOpen hClean using hV
  refine ⟨v,fun m => ⟨hv m,hVOpen m⟩,?_⟩
  refine exists_equilateral_shortcut_limit R x y v (J ∘ R) a (fun j => (s j).delta/2)
    (fun j => (s j).cap) (fun m => hR₀.trans_le (hPos m)) hR (hJ.comp hR) ha hA
    (fun j => half_pos (s j).delta_pos) hγ (fun m z hz => (hVOpen m z hz).2) ?_ hClean
  intro m j hj
  have hAvoid : ω m ∉ manyPhysicalWideIntervals (R m) Wguard (a j) (s j).cap := by
    intro hm
    apply hGood m
    apply mem_iUnion.mpr
    refine ⟨⟨j,hj⟩,Or.inr ?_⟩
    rwa [hs j]
  exact (euclideanPathPacking_lt_of_no_manyPhysicalWideIntervals (v m) (hv m) (hVOpen m) hAvoid).le

theorem exists_equilateral_quad_good_events_of_unit
    (straighten : ShortcutArcStraightening PhysicalPlane)
    (p : ℝ → Set.Icc (0 : ℝ) 1) {W Wguard γ q C β ε : ℝ}
    (hW : 0 < W) (hWguard : W < Wguard) (hγ : 0 < γ) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hC : 0 ≤ C) (hβ : 0 < β) (hε : 0 < ε) (raw : ShortcutUnitPublishedInputs p q C β)
    {A D : Set PhysicalPlane} (hA : IsClosed A) (hD : IsClosed D)
    (hGap : ∀ u ∈ A, ∀ v ∈ D, 6*γ < dist u v) :
    ∃ (bad : ℝ → Set Config) (R₀ : ℝ), 0 < R₀ ∧
      (∀ R ≥ R₀, (siteLaw (p R)).real (bad R) ≤ ε) ∧
      ∀ (R : ℕ → ℝ) (ω : ℕ → Config) (x y : ℕ → Site),
        Tendsto R atTop atTop → (∀ m, R₀ ≤ R m) → (∀ m, ω m ∉ bad (R m)) →
        (∀ m, scaledEquilateral (R m) (x m) ∈ A) → (∀ m, scaledEquilateral (R m) (y m) ∈ D) →
        (∀ m, ∃ w : latticeWalkGraph.Walk (x m) (y m), w.IsPath ∧
          ∀ z ∈ w.support, z ∈ openSites (ω m) ∧ ‖scaledEquilateral (R m) z‖ ≤ W) →
        ∃ (Q : ShortcutQuad PhysicalPlane) (φ : ℕ → ℕ), StrictMono φ ∧
          Q.firstSide ⊆ shortcutTargetEnlargement A (5*γ) ∧ Q.lastSide ⊆ shortcutTargetEnlargement D (5*γ) ∧
          ∀ᶠ m in atTop, Q.crossedBy (openEquilateralTiles (R (φ m)) (ω (φ m))) := by
  obtain ⟨bad,R₀,J,N,hR₀,hBad,_,hGood⟩ := exists_equilateral_compact_good_events_of_unit p hW hWguard hγ
    hq hq₁ hC hβ hε raw
  refine ⟨bad,R₀,hR₀,hBad,?_⟩
  intro R ω x y hR hPos hOk hx hy hPaths
  obtain ⟨v,hv,⟨L⟩⟩ := hGood R ω x y hR hPos hOk hPaths
  obtain ⟨Q,hQU,hQV,hCross⟩ := L.exists_fixed_quad_crossed_by_late_open_tiles straighten ω
    (fun m => hR₀.trans_le (hPos m)) hγ hA hD hGap hx hy (fun m z hz => ((hv m).2 z hz).1)
  exact ⟨Q,L.subsequence,L.strict,hQU,hQV,hCross⟩

theorem ShortcutQuadTopology.exists_upper_shortcut_good_events_of_unit
    {State : Type*} [TopologicalSpace State] (D : ShortcutQuadTopology State)
    (straighten : ShortcutArcStraightening PhysicalPlane)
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
  obtain ⟨bad,R₀,hR₀,hBad,hGood⟩ := exists_equilateral_quad_good_events_of_unit straighten p hW hWguard hγ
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

theorem ShortcutQuadCoupling.eventually_disagreement_le_of_unit
    {X State : Type*} [MeasurableSpace X] [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {μ : Measure X} [IsFiniteMeasure μ] {D : ShortcutQuadTopology State}
    {R : ℕ → ℝ} {p : ℝ → Set.Icc (0 : ℝ) 1}
    (K : ShortcutQuadCoupling μ D R p) (hR₀ : ∀ n, 0 < R n) (hR : Tendsto R atTop atTop)
    (straighten : ShortcutArcStraightening PhysicalPlane)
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
  obtain ⟨bad,T,_,hBad,hUpper⟩ := D.exists_upper_shortcut_good_events_of_unit straighten p hW hWguard hγ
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


#print axioms exists_equilateral_quad_good_events_of_unit
#print axioms ShortcutQuadCoupling.eventually_disagreement_le_of_unit

end KiwiLean.R404.Triangular

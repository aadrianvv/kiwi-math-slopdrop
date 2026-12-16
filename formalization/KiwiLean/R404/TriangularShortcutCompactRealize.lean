import KiwiLean.R404.TriangularShortcutQuadStateLaw

/-! R404: use the literal GPS/Schramm--Smirnov compact connected
crossing convention, including the boundary of the quad. The upper
direction sends a continuous path image to a compact connected
crossing. The lower direction is through the connected Voronoi-tile
partition, not through an unproved path-connectedness assertion. -/

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

namespace KiwiLean.R404

/-- Literal compact connected crossing joining the marked sides.
Using a subset of the closed quad allows touching its other sides. -/
def ShortcutQuad.crossedByCompact {X : Type*} [TopologicalSpace X] (Q : ShortcutQuad X)
    (U : Set X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ IsPreconnected K ∧ K ⊆ Q.rectangle ∩ U ∧
    (K ∩ Q.firstSide).Nonempty ∧ (K ∩ Q.lastSide).Nonempty

theorem ShortcutQuad.crossedBy.crossedByCompact {X : Type*} [TopologicalSpace X]
    {Q : ShortcutQuad X} {U : Set X} (h : Q.crossedBy U) : Q.crossedByCompact U := by
  obtain ⟨f,s,t,hf,⟨hst,hs,ht,hQuad⟩,hU⟩ := h
  let K := f '' Icc s t
  refine ⟨K, isClosed_Icc.isCompact.image hf,
    (isConnected_shortcutTime_Icc hst.le).isPreconnected.image f hf.continuousOn, ?_, ?_, ?_⟩
  · rintro x ⟨u, hu, rfl⟩
    exact ⟨hQuad u hu, hU u hu⟩
  · exact ⟨f s, mem_image_of_mem f ⟨le_rfl, hst.le⟩, hs⟩
  · exact ⟨f t, mem_image_of_mem f ⟨hst.le, le_rfl⟩, ht⟩

namespace Triangular

/-- The state reads compact connected open crossings of the literal
closed Voronoi hexagons. No path-realization equality is imposed. -/
def ShortcutQuadTopology.realizesCompact {State : Type*} [TopologicalSpace State]
    (D : ShortcutQuadTopology State) (y : State) (R : ℝ) (ω : Config) : Prop :=
  ∀ Q, Q ∈ D.crossed y ↔ Q.crossedByCompact (openEquilateralTiles R ω)

structure ShortcutCompactQuadStateEncoding {State : Type*}
    [TopologicalSpace State] [MeasurableSpace State] (D : ShortcutQuadTopology State) where
  encode : ℝ → Config → State
  measurable : ∀ R > (0 : ℝ), Measurable (encode R)
  realizes : ∀ R > (0 : ℝ), ∀ ω, D.realizesCompact (encode R ω) R ω

theorem ShortcutQuad.crossedByCompact_openEquilateralTiles_yields_walk
    {Q : ShortcutQuad PhysicalPlane} {R : ℝ} (hR : 0 < R) {ω : Config}
    (hCross : Q.crossedByCompact (openEquilateralTiles R ω)) {A B : Set PhysicalPlane}
    (hA : ∀ u ∈ Q.firstSide, closedBall u ((2/3 : ℝ)*R⁻¹) ⊆ A)
    (hB : ∀ u ∈ Q.lastSide, closedBall u ((2/3 : ℝ)*R⁻¹) ⊆ B) :
    ∃ x y : Site, scaledEquilateral R x ∈ A ∧ scaledEquilateral R y ∈ B ∧ Walk (openSites ω) x y := by
  obtain ⟨K, hK, hCon, hKU, ⟨a, haK, haQ⟩, ⟨b, hbK, hbQ⟩⟩ := hCross
  obtain ⟨x,hx,hxa⟩ := mem_iUnion₂.mp (hKU haK).2
  obtain ⟨y,hy,hyb⟩ := mem_iUnion₂.mp (hKU hbK).2
  refine ⟨x,y,hA a haQ ?_,hB b hbQ ?_,?_⟩
  · rw [mem_closedBall,dist_comm]
    exact dist_to_equilateralVoronoi_center_le hR hxa
  · rw [mem_closedBall,dist_comm]
    exact dist_to_equilateralVoronoi_center_le hR hyb
  · exact walk_of_compact_preconnected_openEquilateralTiles hR hK hCon
      (hKU.trans inter_subset_right) hx hy ⟨a, haK, hxa⟩ ⟨b, hbK, hyb⟩

private theorem compact_closedBall_subset_target_of_near_side
    {S A : Set PhysicalPlane} {d r : ℝ} (h : cthickening d S ⊆ interior A)
    (hr : r ≤ d/2) {u : PhysicalPlane} (hu : u ∈ thickening (d/2) S) :
    closedBall u r ⊆ A := by
  intro v hv
  obtain ⟨z,hz,huz⟩ := mem_thickening_iff.mp hu
  exact interior_subset (h (mem_cthickening_of_dist_le v z d S hz (by
    linarith only [dist_triangle v u z,huz,mem_closedBall.mp hv,hr])))

theorem ShortcutQuadTopology.eventually_connection_of_limit_compact_hit
    {State : Type*} [TopologicalSpace State] (D : ShortcutQuadTopology State)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {ω : ℕ → Config}
    {F : ℕ → State} {k : State} (hF : Tendsto F atTop (𝓝 k))
    (hModel : ∀ n, 0 < R n → ∀ Q : ShortcutQuad PhysicalPlane, Q ∈ D.crossed (F n) →
      Q.crossedByCompact (openEquilateralTiles (R n) (ω n)))
    {A B : Set PhysicalPlane} (hHit : D.hits (interior A) (interior B) k) :
    ∀ᶠ n in atTop, shortcutConnection (R n) A B (ω n) := by
  obtain ⟨Q,hQ,hA,hB⟩ := hHit
  obtain ⟨d,hd,hD⟩ := Q.isCompact_firstSide.exists_cthickening_subset_open isOpen_interior hA
  obtain ⟨e,he,hE⟩ := Q.isCompact_lastSide.exists_cthickening_subset_open isOpen_interior hB
  have hHit' : D.hits (thickening (d/2) Q.firstSide) (thickening (e/2) Q.lastSide) k :=
    ⟨Q,hQ,self_subset_thickening (half_pos hd) _,self_subset_thickening (half_pos he) _⟩
  have hLate : ∀ᶠ n in atTop, D.hits (thickening (d/2) Q.firstSide) (thickening (e/2) Q.lastSide) (F n) :=
    hF ((D.openHits _ _ isOpen_thickening isOpen_thickening).mem_nhds hHit')
  have hInv : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
  have hSmall : ∀ᶠ n in atTop, (R n)⁻¹ < min (d/2) (e/2) :=
    hInv (Iio_mem_nhds (lt_min (half_pos hd) (half_pos he)))
  filter_upwards [hLate,hSmall,hR.eventually (eventually_gt_atTop (0 : ℝ))] with n
    ⟨L,hL,hLA,hLB⟩ hδ hPos
  have hn : 0 ≤ (R n)⁻¹ := inv_nonneg.mpr hPos.le
  have hδa : (2/3 : ℝ)*(R n)⁻¹ ≤ d/2 := by
    linarith only [hn,hδ.trans_le (min_le_left _ _)]
  have hδb : (2/3 : ℝ)*(R n)⁻¹ ≤ e/2 := by
    linarith only [hn,hδ.trans_le (min_le_right _ _)]
  exact ShortcutQuad.crossedByCompact_openEquilateralTiles_yields_walk hPos (hModel n hPos L hL)
    (fun u hu => compact_closedBall_subset_target_of_near_side hD hδa (hLA hu))
    (fun u hu => compact_closedBall_subset_target_of_near_side hE hδb (hLB hu))

theorem ShortcutQuadTopology.exists_upper_shortcut_good_events_of_unit_compact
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
        (∀ n, 0 < R n → ∀ Q : ShortcutQuad PhysicalPlane,
          Q.crossedByCompact (openEquilateralTiles (R n) (ω n)) → Q ∈ D.crossed (F n)) →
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
    (hF.comp ((hψ.comp hφ).tendsto_atTop)) (hQ.mono (fun m hm =>
      hModel (ψ (φ m)) (hR₀.trans_le (hψAll (φ m)).2) Q hm.crossedByCompact))
  exact hNo ⟨Q,hQL,hQA,hQB⟩

#print axioms KiwiLean.R404.ShortcutQuad.crossedBy.crossedByCompact
#print axioms ShortcutQuad.crossedByCompact_openEquilateralTiles_yields_walk
#print axioms ShortcutQuadTopology.eventually_connection_of_limit_compact_hit
#print axioms ShortcutQuadTopology.exists_upper_shortcut_good_events_of_unit_compact

end Triangular

end KiwiLean.R404

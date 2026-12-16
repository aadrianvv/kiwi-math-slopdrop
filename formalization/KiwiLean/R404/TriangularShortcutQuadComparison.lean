import KiwiLean.R404.TriangularShortcutQuadUpper
import KiwiLean.R404.TriangularReservoirArmMoments
import KiwiLean.R404.ShortcutEventComparison

/-! R404 SHORTCUTS §5: actual measurable graph connectivity events
and their Bernoulli-to-quad coupled error estimate at finite target
enlargement. Benign exceptional events use measurable envelopes
without changing their measure. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal Topology symmDiff

namespace KiwiLean.R404.Triangular

theorem measurableSet_shortcutConnection (R : ℝ) (A B : Set PhysicalPlane) :
    MeasurableSet {ω | shortcutConnection R A B ω} := by
  let X := {x : Site // scaledEquilateral R x ∈ A}
  let Y := {y : Site // scaledEquilateral R y ∈ B}
  have H : {ω | shortcutConnection R A B ω} =
      ⋃ x : X, ⋃ y : Y, {ω | Walk (openSites ω) x.val y.val} := by
    ext ω
    simp only [shortcutConnection,mem_ofPred_eq,mem_iUnion]
    exact ⟨fun ⟨x,y,hx,hy,hw⟩ => ⟨⟨x,hx⟩,⟨y,hy⟩,hw⟩,
      fun ⟨x,y,hw⟩ => ⟨x.val,y.val,x.property,y.property,hw⟩⟩
  rw [H]
  exact MeasurableSet.iUnion (fun x => MeasurableSet.iUnion (fun y => measurableSet_walk
    (fun z => (measurableSet_singleton true).preimage (measurable_pi_apply z)) x.val y.val))

theorem measurableSet_boundedShortcutConnection {R : ℝ} (hR : 0 < R) (W : ℝ)
    (A B : Set PhysicalPlane) :
    MeasurableSet {ω | boundedShortcutConnection R W A B ω} := by
  have H : ReadsColors (locatedDisk R 0 W) {ω | boundedShortcutConnection R W A B ω} := by
    intro ω ω' he
    have H (ω ω' : Config) (he : EqOn ω ω' (locatedDisk R 0 W))
        (h : boundedShortcutConnection R W A B ω) : boundedShortcutConnection R W A B ω' := by
      obtain ⟨x,y,hx,hy,w,hw,hOpen⟩ := h
      refine ⟨x,y,hx,hy,w,hw,fun z hz => ?_⟩
      obtain ⟨hO,hW⟩ := hOpen z hz
      have hh : z ∈ locatedDisk R 0 W := by
        change dist (scaledEquilateral R z) 0 ≤ W
        rwa [dist_zero_right]
      refine ⟨?_,hW⟩
      change ω' z = true
      rw [← he hh]
      exact hO
    exact ⟨H ω ω' he,H ω' ω he.symm⟩
  exact H.measurableSet (finite_locatedDisk hR 0 W)

structure ShortcutQuadCoupling
    {X State : Type*} [MeasurableSpace X] [TopologicalSpace State] [MeasurableSpace State]
    (μ : Measure X) (D : ShortcutQuadTopology State) (R : ℕ → ℝ)
    (p : ℝ → Set.Icc (0 : ℝ) 1) where
  config : ℕ → X → Config
  law : ∀ n, MeasurePreserving (config n) μ (siteLaw (p (R n)))
  samples : ℕ → X → State
  limit : X → State
  limit_measurable : Measurable limit
  converges : ∀ᵐ x ∂μ, Tendsto (fun n => samples n x) atTop (𝓝 (limit x))
  realizes : ∀ n x, D.realizes (samples n x) (R n) (config n x)

def ShortcutQuadCoupling.connectionEvent
    {X State : Type*} [MeasurableSpace X] [TopologicalSpace State] [MeasurableSpace State]
    {μ : Measure X} {D : ShortcutQuadTopology State} {R : ℕ → ℝ} {p : ℝ → Set.Icc (0 : ℝ) 1}
    (K : ShortcutQuadCoupling μ D R p) (A B : Set PhysicalPlane) (n : ℕ) : Set X :=
  {x | shortcutConnection (R n) A B (K.config n x)}

def ShortcutQuadCoupling.boundedConnectionEvent
    {X State : Type*} [MeasurableSpace X] [TopologicalSpace State] [MeasurableSpace State]
    {μ : Measure X} {D : ShortcutQuadTopology State} {R : ℕ → ℝ} {p : ℝ → Set.Icc (0 : ℝ) 1}
    (K : ShortcutQuadCoupling μ D R p) (W : ℝ) (A B : Set PhysicalPlane) (n : ℕ) : Set X :=
  {x | boundedShortcutConnection (R n) W A B (K.config n x)}

def ShortcutQuadCoupling.limitEvent
    {X State : Type*} [MeasurableSpace X] [TopologicalSpace State] [MeasurableSpace State]
    {μ : Measure X} {D : ShortcutQuadTopology State} {R : ℕ → ℝ} {p : ℝ → Set.Icc (0 : ℝ) 1}
    (K : ShortcutQuadCoupling μ D R p) (U V : Set PhysicalPlane) : Set X :=
  {x | D.hits U V (K.limit x)}

theorem ShortcutQuadCoupling.measurableSet_limitEvent
    {X State : Type*} [MeasurableSpace X] [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {μ : Measure X} {D : ShortcutQuadTopology State} {R : ℕ → ℝ} {p : ℝ → Set.Icc (0 : ℝ) 1}
    (K : ShortcutQuadCoupling μ D R p) {U V : Set PhysicalPlane} (hU : IsOpen U) (hV : IsOpen V) :
    MeasurableSet (K.limitEvent U V) :=
  (D.openHits U V hU hV).measurableSet.preimage K.limit_measurable

theorem ShortcutQuadCoupling.eventually_disagreement_le
    {X State : Type*} [MeasurableSpace X] [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {μ : Measure X} [IsFiniteMeasure μ] {D : ShortcutQuadTopology State}
    {R : ℕ → ℝ} {p : ℝ → Set.Icc (0 : ℝ) 1}
    (K : ShortcutQuadCoupling μ D R p) (hR₀ : ∀ n, 0 < R n) (hR : Tendsto R atTop atTop)
    (straighten : ShortcutArcStraightening PhysicalPlane)
    {W Wguard γ q C β ε outside η : ℝ} (hW : 0 < W) (hWguard : W < Wguard)
    (hγ : 0 < γ) (hq : 0 < q) (hq₁ : q ≤ 1) (hC : 0 ≤ C) (hβ : 0 < β) (hε : 0 < ε)
    (raw : ShortcutPublishedInputs p q C β)
    {A B : Set PhysicalPlane} (hA : IsClosed A) (hB : IsClosed B)
    (hGap : ∀ u ∈ A, ∀ v ∈ B, 6*γ < dist u v)
    (hOutside : ∀ᶠ n in atTop, μ.real (K.connectionEvent A B n \ K.boundedConnectionEvent W A B n) ≤ outside)
    (hη : 0 < η) :
    ∀ᶠ n in atTop, μ.real (K.connectionEvent A B n ∆ K.limitEvent (interior A) (interior B)) ≤
      ε+outside+μ.real (K.limitEvent (shortcutTargetEnlargement A (5*γ)) (shortcutTargetEnlargement B (5*γ)) \
        K.limitEvent (interior A) (interior B))+η := by
  obtain ⟨bad,T,_,hBad,hUpper⟩ := D.exists_upper_shortcut_good_events straighten p hW hWguard hγ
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

#print axioms ShortcutQuadCoupling.eventually_disagreement_le

end KiwiLean.R404.Triangular

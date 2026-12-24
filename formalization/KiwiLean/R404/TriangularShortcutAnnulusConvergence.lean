import KiwiLean.R404.TriangularShortcutUnitComparison
import KiwiLean.R404.TriangularShortcutGoodRadii

/-! R404 SHORTCUTS §5: actual centered or relocated annulus tests
converge in probability under a quad coupling at every good pair of
radii. First exit gives an exact uniformly bounded lattice witness,
so no large-box or additional convergence hypothesis is used here. -/

noncomputable section

open Set Filter Function Metric MeasureTheory ProbabilityTheory
open scoped ENNReal Topology symmDiff

namespace KiwiLean.R404.Triangular

theorem exists_simple_latticeGraphWalk_of_walk {U : Set Site} {x y : Site} (h : Walk U x y) :
    ∃ p : latticeWalkGraph.Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ U := by
  have H (u : Site) (h : Walk U x u) : ∃ p : latticeWalkGraph.Walk x u, ∀ z ∈ p.support, z ∈ U := by
    obtain ⟨hx,hp⟩ := h
    induction hp with
    | refl => exact ⟨.nil,by simpa using hx⟩
    | @tail a b _ he ih =>
      obtain ⟨p,hp⟩ := ih
      refine ⟨p.concat he.1,fun v hv => ?_⟩
      rw [SimpleGraph.Walk.support_concat,List.mem_append,List.mem_singleton] at hv
      exact hv.elim (hp v) (fun h => h.symm ▸ he.2)
  obtain ⟨w,hw⟩ := H y h
  exact ⟨w.bypass,w.bypass_isPath,fun z hz => hw z (w.support_bypass_subset_support hz)⟩

theorem shortcutTargetEnlargement_closedBall_subset (z : PhysicalPlane) (r e : ℝ) :
    shortcutTargetEnlargement (closedBall z r) e ⊆ ball z (r+e) := by
  rintro x ⟨u,hu,h⟩
  have H := dist_triangle x u z
  exact mem_ball.mpr (by linarith only [H,mem_closedBall.mp hu,h])

theorem shortcutTargetEnlargement_closedExterior_subset (z : PhysicalPlane) (b e : ℝ) :
    shortcutTargetEnlargement (shortcutClosedExterior z b) e ⊆ shortcutOpenExterior z (b-e) := by
  rintro x ⟨u,hu,h⟩
  change b ≤ dist u z at hu
  change b-e < dist x z
  have H := dist_triangle u x z
  rw [dist_comm u x] at H
  linarith only [H,hu,h]

theorem boundedShortcutConnection_of_annulus_first_exit {R r b : ℝ} (hR : 1 ≤ R)
    (z : PhysicalPlane) (hrb : r < b) {ω : Config}
    (h : shortcutConnection R (closedBall z r) (shortcutClosedExterior z b) ω) :
    boundedShortcutConnection R (‖z‖+b+1) (closedBall z r) (shortcutClosedExterior z b) ω := by
  obtain ⟨x,y,hx,hy,hw⟩ := h
  obtain ⟨t,ht,htW⟩ := hw.first_exit_locatedDisk (zero_lt_one.trans_le hR)
    ((mem_closedBall.mp hx).trans_lt hrb) hy
  obtain ⟨v,hv,hvOpen⟩ := exists_simple_latticeGraphWalk_of_walk htW
  refine ⟨x,t,hx,ht,v,hv,fun u hu => ⟨(hvOpen u hu).1,?_⟩⟩
  have hLoc : dist (scaledEquilateral R u) z ≤ b+R⁻¹ := (hvOpen u hu).2
  have H := dist_triangle (scaledEquilateral R u) z (0 : PhysicalPlane)
  rw [dist_zero_right,dist_zero_right] at H
  linarith only [H,hLoc,inv_le_one_of_one_le₀ hR]

theorem ShortcutQuadCoupling.tendsto_annulus_disagreement
    {X State : Type*} [MeasurableSpace X] [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {μ : Measure X} [IsFiniteMeasure μ] {D : ShortcutQuadTopology State}
    {R : ℕ → ℝ} {p : ℝ → Set.Icc (0 : ℝ) 1}
    (K : ShortcutQuadCoupling μ D R p) (hR₀ : ∀ n, 0 < R n) (hR : Tendsto R atTop atTop)
    (straighten : ShortcutArcStraightening PhysicalPlane)
    {q C β : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hC : 0 ≤ C) (hβ : 0 < β)
    (raw : ShortcutUnitPublishedInputs p q C β) (z : PhysicalPlane) {r b : ℝ}
    (hr : 0 < r) (hrb : r < b) {ν : Measure State} [IsFiniteMeasure ν]
    (hLaw : MeasurePreserving K.limit μ ν)
    (hGood : ShortcutDiagonalGood (fun t => ν.real (D.limitAnnulus z t.1 t.2)) r b) :
    Tendsto (fun n => μ.real (K.connectionEvent (closedBall z r) (shortcutClosedExterior z b) n ∆
      (K.limit ⁻¹' D.limitAnnulus z r b))) atTop (𝓝 0) := by
  let A := closedBall z r
  let B := shortcutClosedExterior z b
  let L := K.limit ⁻¹' D.limitAnnulus z r b
  let f (t : ℝ × ℝ) := ν.real (D.limitAnnulus z t.1 t.2)
  have hMono (c : ℝ) : Monotone (fun u : ℝ => f (u,c-u)) :=
    fun _ _ h => measureReal_mono (D.limitAnnulus_mono z h (sub_le_sub_left h c))
  have hb : 0 < b := hr.trans hrb
  have hL : K.limitEvent (interior A) (interior B) = L := by
    change K.limitEvent (interior (closedBall z r)) (interior (shortcutClosedExterior z b)) = L
    rw [interior_closedBall z hr.ne',interior_shortcutClosedExterior z hb]
    rfl
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  obtain ⟨t,ht,hSmall⟩ := hGood.exists_smaller_positive_change hMono
    (show 0 < ε/4 by positivity) (show 0 < (b-r)/2 by linarith only [hrb])
  let γ := t/5
  have hγ : 0 < γ := by dsimp [γ]; exact div_pos ht.1 (by norm_num)
  have hT : 5*γ = t := by dsimp [γ]; ring
  have hGap (u : PhysicalPlane) (hu : u ∈ A) (v : PhysicalPlane) (hv : v ∈ B) :
      6*γ < dist u v := by
    change dist u z ≤ r at hu
    change b ≤ dist v z at hv
    have H := dist_triangle v u z
    rw [dist_comm v u] at H
    have hts : t < (b-r)/2 := ht.2
    dsimp [γ]
    linarith only [H,hu,hv,hts,ht.1]
  let W := ‖z‖+b+1
  have hW : 0 < W := by dsimp [W]; positivity
  have hOut : ∀ᶠ n in atTop, μ.real (K.connectionEvent A B n \ K.boundedConnectionEvent W A B n) ≤ 0 := by
    filter_upwards [(tendsto_atTop.1 hR) 1] with n hn
    have H : K.connectionEvent A B n \ K.boundedConnectionEvent W A B n = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro x ⟨hx,hn'⟩
      exact hn' (boundedShortcutConnection_of_annulus_first_exit hn z hrb hx)
    simp only [H,measureReal_empty,le_rfl]
  let LP := K.limitEvent (shortcutTargetEnlargement A (5*γ)) (shortcutTargetEnlargement B (5*γ))
  let L' := K.limit ⁻¹' D.limitAnnulus z (r+t) (b-t)
  have hIncl : LP ⊆ L' := by
    intro x h
    change K.limit x ∈ D.limitAnnulus z (r+t) (b-t)
    rw [show r+t = r+5*γ by rw [hT], show b-t = b-5*γ by rw [hT]]
    exact D.hits_mono (shortcutTargetEnlargement_closedBall_subset z r (5*γ))
      (shortcutTargetEnlargement_closedExterior_subset z b (5*γ)) h
  have hLL' : L ⊆ L' := preimage_mono (D.limitAnnulus_mono z (by linarith only [ht.1])
    (by linarith only [ht.1]))
  have hLm : MeasurableSet L := (D.isOpen_limitAnnulus z r b).measurableSet.preimage hLaw.measurable
  have hMass (a b : ℝ) : μ.real (K.limit ⁻¹' D.limitAnnulus z a b) = f (a,b) := by
    rw [← map_measureReal_apply hLaw.measurable (D.isOpen_limitAnnulus z a b).measurableSet,hLaw.map_eq]
  have hLP : μ.real (LP \ L) < ε/4 := by
    have H : μ.real (LP \ L) ≤ μ.real L' - μ.real L := by
      rw [← measureReal_sdiff hLL' hLm]
      exact measureReal_mono (sdiff_subset_sdiff_left hIncl)
    change μ.real (LP \ L) ≤ μ.real (K.limit ⁻¹' D.limitAnnulus z (r+t) (b-t)) -
      μ.real (K.limit ⁻¹' D.limitAnnulus z r b) at H
    rw [hMass,hMass] at H
    linarith only [H,hSmall]
  have hErr := K.eventually_disagreement_le_of_unit hR₀ hR straighten hW
    (show W < W+1 by linarith) hγ hq hq₁ hC hβ (show 0 < ε/4 by positivity)
    raw isClosed_closedBall (isClosed_shortcutClosedExterior z b) hGap hOut (show 0 < ε/4 by positivity)
  rw [hL] at hErr
  filter_upwards [hErr] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  exact hn.trans_lt (by linarith only [hLP,hε])

#print axioms ShortcutQuadCoupling.tendsto_annulus_disagreement

end KiwiLean.R404.Triangular

import KiwiLean.R404.ShortcutWeakBooleanLaw
import KiwiLean.R404.Dec23InteriorCompactRealize
import KiwiLean.R404.Dec23RecordWideBoxProbability
import KiwiLean.R404.TriangularShortcutGoodRadii

/-! R404: weak-law calibration without a Skorokhod or configuration coupling.
Actual unrestricted disk pairs and the local interior compact arc crossing
argument give lower and upper tests on every convergent state sequence. The
large-box error comes from strict native monochrome record rings. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

namespace KiwiLean.R404.Triangular

section
variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {D : ShortcutQuadTopology S} (encode : ℝ → Config → S)
  (realizes : ∀ R > (0 : ℝ), ∀ ω Q, Q ∈ D.crossed (encode R ω) ↔
    Q.interiorCompactCrossed (openEquilateralTiles R ω))
  {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
  {p : ℝ → Set.Icc (0 : ℝ) 1}
  (straighten : GPSArc.InteriorArcCharts PhysicalPlane)
  {q C β : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hC : 0 ≤ C) (hβ : 0 < β)
  (raw : ShortcutUnitPublishedInputs p q C β) (ν : Measure S) [hν : IsFiniteMeasure ν]

include realizes hR straighten hq hq₁ hC hβ raw

omit hν in
theorem weaklyCalibratedBit_shortcutConnection_interior {A B : Set PhysicalPlane}
    (hA : IsClosed A) (hB : IsClosed B)
    (approx : ∀ ε > (0 : ℝ), ∃ (γ W : ℝ) (Lplus : Set S),
      0 < γ ∧ 0 < W ∧ (∀ u ∈ A, ∀ v ∈ B, 6*γ < dist u v) ∧
      (∀ ⦃y⦄, D.hits (shortcutTargetEnlargement A (5*γ)) (shortcutTargetEnlargement B (5*γ)) y → y ∈ Lplus) ∧
      (∀ ⦃y⦄, D.hits (interior A) (interior B) y → y ∈ Lplus) ∧
      ν.real (Lplus \ D.hits (interior A) (interior B)) ≤ ε ∧
      ∀ᶠ n in atTop, (siteLaw (p (R n))).real
        ({ω | shortcutConnection (R n) A B ω} \ {ω | boundedShortcutConnection (R n) W A B ω}) ≤ ε/2) :
    WeaklyCalibratedBit (fun n => siteLaw (p (R n))) ν (fun n => encode (R n))
      (fun n => {ω | shortcutConnection (R n) A B ω}) (D.hits (interior A) (interior B)) := by
  refine ⟨fun n => measurableSet_shortcutConnection (R n) A B,
    (D.openHits _ _ isOpen_interior isOpen_interior).measurableSet, ?_, ?_⟩
  · intro k x y hk hx hy
    exact D.eventually_connection_of_limit_interior_compact_hit (hR.comp hk) hx
      (fun n hn Q hQ => (realizes (R (k n)) hn (x n) Q).mp hQ) hy
  intro ε hε
  obtain ⟨γ, W, Lplus, hγ, hW, hGap, hEnlarge, hIncl, hGapMass, hOut⟩ := approx ε hε
  obtain ⟨bad,T,_,hBad,hUpper⟩ := D.exists_upper_shortcut_good_events_of_unit_interior_compact
    straighten p hW (show W < W+1 by linarith) hγ hq hq₁ hC hβ (show 0 < ε/2 by positivity)
    raw hA hB hGap
  let Bad (n : ℕ) := bad (R n) ∪
    ({ω | shortcutConnection (R n) A B ω} \ {ω | boundedShortcutConnection (R n) W A B ω})
  refine ⟨Lplus, Bad, hIncl, hGapMass, ?_, ?_⟩
  · filter_upwards [hOut, (tendsto_atTop.1 hR) T] with n hn hnR
    have H := measureReal_union_le (μ := siteLaw (p (R n))) (bad (R n))
      ({ω | shortcutConnection (R n) A B ω} \ {ω | boundedShortcutConnection (R n) W A B ω})
    have H' := hBad (R n) hnR
    change (siteLaw (p (R n))).real (Bad n) ≤ ε
    dsimp only [Bad]
    linarith only [H, H', hn]
  · intro k x y hk hx hy
    have hNo : ¬ D.hits (shortcutTargetEnlargement A (5*γ)) (shortcutTargetEnlargement B (5*γ)) y :=
      fun h => hy (hEnlarge h)
    have H := hUpper (R ∘ k) x (fun n => encode (R (k n)) (x n)) y (hR.comp hk) hx
      (fun n hn Q hQ => (realizes (R (k n)) hn (x n) Q).mpr hQ) hNo
    filter_upwards [H] with n hn hE'
    by_cases hW' : boundedShortcutConnection (R (k n)) W A B (x n)
    · exact Or.inl (hn hW')
    · exact Or.inr ⟨hE', hW'⟩

include hν

theorem weaklyCalibratedBit_fullPlaneDiskPair_interior (z w : PhysicalPlane) {r : ℝ}
    (hr : 0 < r) (hzw : 2*r < dist z w)
    (hGood : ShortcutRightGood (fun a => ν.real (D.limitPair z w a)) r) :
    WeaklyCalibratedBit (fun n => siteLaw (p (R n))) ν (fun n => encode (R n))
      (fun n => {ω | shortcutConnection (R n) (closedBall z r) (closedBall w r) ω}) (D.limitPair z w r) := by
  let A := closedBall z r
  let B := closedBall w r
  have hL : D.hits (interior A) (interior B) = D.limitPair z w r := by
    change D.hits (interior (closedBall z r)) (interior (closedBall w r)) = _
    rw [interior_closedBall z hr.ne', interior_closedBall w hr.ne']
    rfl
  rw [← hL]
  apply weaklyCalibratedBit_shortcutConnection_interior encode realizes hR straighten hq hq₁ hC hβ raw ν
    (show IsClosed A from isClosed_closedBall) (show IsClosed B from isClosed_closedBall)
  rw [hL]
  intro ε hε
  let f (a : ℝ) := ν.real (D.limitPair z w a)
  have hMono : Monotone f := fun _ _ h => measureReal_mono (fun _ hp =>
    D.hits_mono (ball_subset_ball h) (ball_subset_ball h) hp)
  obtain ⟨t, ht, hSmall⟩ := hGood.exists_smaller_positive_change hMono hε
    (show 0 < (dist z w-2*r)/2 by linarith only [hzw])
  let γ := t/5
  have hT : 5*γ = t := by dsimp [γ]; ring
  have hGap (u : PhysicalPlane) (hu : u ∈ A) (v : PhysicalPlane) (hv : v ∈ B) :
      6*γ < dist u v := by
    change dist u z ≤ r at hu
    change dist v w ≤ r at hv
    have H := dist_triangle z u w
    have H' := dist_triangle u v w
    rw [dist_comm z u] at H
    dsimp [γ]
    linarith only [H, H', hu, hv, ht.1, ht.2]
  let W₀ := max ‖z‖ ‖w‖ + r
  have hW₀ : 0 ≤ W₀ := by dsimp [W₀]; positivity
  have hWA : A ⊆ closedBall 0 W₀ := by
    intro u hu
    change dist u 0 ≤ W₀
    exact (dist_triangle u z 0).trans (by
      rw [dist_zero_right]; linarith only [mem_closedBall.mp hu, le_max_left ‖z‖ ‖w‖])
  have hWB : B ⊆ closedBall 0 W₀ := by
    intro u hu
    change dist u 0 ≤ W₀
    exact (dist_triangle u w 0).trans (by
      rw [dist_zero_right]; linarith only [mem_closedBall.mp hu, le_max_right ‖z‖ ‖w‖])
  obtain ⟨W, hW, hBox⟩ := RecordWideBox.eventual_shortcutConnection_bounded_window p hW₀ hWA hWB
    (show 0 < ε/2 by positivity)
  let Lplus := D.limitPair z w (r+t)
  have hIncl : D.limitPair z w r ⊆ Lplus := by
    intro y hy
    exact D.hits_mono (ball_subset_ball (by linarith only [ht.1]))
      (ball_subset_ball (by linarith only [ht.1])) hy
  have hγ : 0 < γ := div_pos ht.1 (by norm_num)
  refine ⟨γ, W, Lplus, hγ, hW, hGap, ?_, hIncl, ?_, hR.eventually hBox⟩
  · rw [hT]
    intro y hy
    exact D.hits_mono (shortcutTargetEnlargement_closedBall_subset z r t)
      (shortcutTargetEnlargement_closedBall_subset w r t) hy
  · rw [measureReal_sdiff hIncl (D.isOpen_limitPair z w r).measurableSet]
    dsimp [Lplus]
    linarith only [hSmall]

end

#print axioms weaklyCalibratedBit_shortcutConnection_interior
#print axioms weaklyCalibratedBit_fullPlaneDiskPair_interior

end KiwiLean.R404.Triangular

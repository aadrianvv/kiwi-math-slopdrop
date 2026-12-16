import KiwiLean.R404.ShortcutWeakBooleanLaw
import KiwiLean.R404.TriangularShortcutPrimitiveDecisions
import KiwiLean.R404.TriangularShortcutCompactRealize

/-! R404: weak-law calibration for the two literal unrestricted
triangular tests used in the multipoint limit. The bounded-window error
for disk pairs is derived from the actual large-box circuit argument;
an annulus needs no such error by its exact first-exit prefix. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology

namespace KiwiLean.R404.Triangular

section
variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {D : ShortcutQuadTopology S} (E : ShortcutCompactQuadStateEncoding D)
  {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
  {p : ℝ → Set.Icc (0 : ℝ) 1}
  (straighten : ShortcutArcStraightening PhysicalPlane)
  {q C β : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hC : 0 ≤ C) (hβ : 0 < β)
  (raw : ShortcutUnitPublishedInputs p q C β) (ν : Measure S) [hν : IsFiniteMeasure ν]

include hR straighten hq hq₁ hC hβ raw

omit hν in
private theorem weaklyCalibratedBit_shortcutConnection {A B : Set PhysicalPlane}
    (hA : IsClosed A) (hB : IsClosed B)
    (approx : ∀ ε > (0 : ℝ), ∃ (γ W : ℝ) (Lplus : Set S),
      0 < γ ∧ 0 < W ∧ (∀ u ∈ A, ∀ v ∈ B, 6*γ < dist u v) ∧
      (∀ ⦃y⦄, D.hits (shortcutTargetEnlargement A (5*γ)) (shortcutTargetEnlargement B (5*γ)) y → y ∈ Lplus) ∧
      (∀ ⦃y⦄, D.hits (interior A) (interior B) y → y ∈ Lplus) ∧
      ν.real (Lplus \ D.hits (interior A) (interior B)) ≤ ε ∧
      ∀ᶠ n in atTop, (siteLaw (p (R n))).real
        ({ω | shortcutConnection (R n) A B ω} \ {ω | boundedShortcutConnection (R n) W A B ω}) ≤ ε/2) :
    WeaklyCalibratedBit (fun n => siteLaw (p (R n))) ν (fun n => E.encode (R n))
      (fun n => {ω | shortcutConnection (R n) A B ω}) (D.hits (interior A) (interior B)) := by
  refine ⟨fun n => measurableSet_shortcutConnection (R n) A B,
    (D.openHits _ _ isOpen_interior isOpen_interior).measurableSet, ?_, ?_⟩
  · intro k x y hk hx hy
    exact D.eventually_connection_of_limit_compact_hit (hR.comp hk) hx
      (fun n hn Q hQ => (E.realizes (R (k n)) hn (x n) Q).mp hQ) hy
  intro ε hε
  obtain ⟨γ, W, Lplus, hγ, hW, hGap, hEnlarge, hIncl, hGapMass, hOut⟩ := approx ε hε
  obtain ⟨bad,T,_,hBad,hUpper⟩ := D.exists_upper_shortcut_good_events_of_unit_compact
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
    have H := hUpper (R ∘ k) x (fun n => E.encode (R (k n)) (x n)) y (hR.comp hk) hx
      (fun n hn Q hQ => (E.realizes (R (k n)) hn (x n) Q).mpr hQ) hNo
    filter_upwards [H] with n hn hE'
    by_cases hW' : boundedShortcutConnection (R (k n)) W A B (x n)
    · exact Or.inl (hn hW')
    · exact Or.inr ⟨hE', hW'⟩

include hν

theorem weaklyCalibratedBit_locatedDiskArm (z : PhysicalPlane) {r b : ℝ}
    (hr : 0 < r) (hrb : r < b)
    (hGood : ShortcutDiagonalGood (fun t => ν.real (D.limitAnnulus z t.1 t.2)) r b) :
    WeaklyCalibratedBit (fun n => siteLaw (p (R n))) ν (fun n => E.encode (R n))
      (fun n => locatedDiskArm (R n) z r b) (D.limitAnnulus z r b) := by
  let A := closedBall z r
  let B := shortcutClosedExterior z b
  have hD (n : ℕ) : locatedDiskArm (R n) z r b = {ω | shortcutConnection (R n) A B ω} := by
    ext ω
    exact mem_locatedDiskArm_iff_shortcutConnection
  have hL : D.hits (interior A) (interior B) = D.limitAnnulus z r b := by
    change D.hits (interior (closedBall z r)) (interior (shortcutClosedExterior z b)) = _
    rw [interior_closedBall z hr.ne', interior_shortcutClosedExterior z (hr.trans hrb)]
    rfl
  simp_rw [hD, ← hL]
  apply weaklyCalibratedBit_shortcutConnection E hR straighten hq hq₁ hC hβ raw ν
    (show IsClosed A from isClosed_closedBall) (isClosed_shortcutClosedExterior z b)
  rw [hL]
  intro ε hε
  let f (t : ℝ × ℝ) := ν.real (D.limitAnnulus z t.1 t.2)
  have hMono (c : ℝ) : Monotone (fun u : ℝ => f (u, c-u)) :=
    fun _ _ h => measureReal_mono (D.limitAnnulus_mono z h (sub_le_sub_left h c))
  obtain ⟨t, ht, hSmall⟩ := hGood.exists_smaller_positive_change hMono hε
    (show 0 < (b-r)/2 by linarith only [hrb])
  let γ := t/5
  let W := ‖z‖+b+1
  have hT : 5*γ = t := by dsimp [γ]; ring
  have hGap (u : PhysicalPlane) (hu : u ∈ A) (v : PhysicalPlane) (hv : v ∈ B) :
      6*γ < dist u v := by
    change dist u z ≤ r at hu
    change b ≤ dist v z at hv
    have H := dist_triangle v u z
    rw [dist_comm v u] at H
    dsimp [γ]
    linarith only [H, hu, hv, ht.1, ht.2]
  let Lplus := D.limitAnnulus z (r+t) (b-t)
  have hIncl : D.limitAnnulus z r b ⊆ Lplus :=
    D.limitAnnulus_mono z (by linarith only [ht.1]) (by linarith only [ht.1])
  have hγ : 0 < γ := div_pos ht.1 (by norm_num)
  have hW : 0 < W := by
    have hb : 0 < b := hr.trans hrb
    dsimp [W]
    positivity
  refine ⟨γ, W, Lplus, hγ, hW, hGap, ?_, hIncl, ?_, ?_⟩
  · rw [hT]
    intro y hy
    exact D.hits_mono (shortcutTargetEnlargement_closedBall_subset z r t)
      (shortcutTargetEnlargement_closedExterior_subset z b t) hy
  · rw [measureReal_sdiff hIncl (D.isOpen_limitAnnulus z r b).measurableSet]
    change ν.real (D.limitAnnulus z (r+t) (b-t)) < ν.real (D.limitAnnulus z r b) + ε at hSmall
    dsimp [Lplus]
    linarith only [hSmall]
  · filter_upwards [(tendsto_atTop.1 hR) 1] with n hn
    have H : ({ω | shortcutConnection (R n) A B ω} \
        {ω | boundedShortcutConnection (R n) W A B ω}) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro x ⟨hx, hx'⟩
      exact hx' (boundedShortcutConnection_of_annulus_first_exit hn z hrb hx)
    rw [H, measureReal_empty]
    positivity

theorem weaklyCalibratedBit_fullPlaneDiskPair (z w : PhysicalPlane) {r : ℝ}
    (hr : 0 < r) (hzw : 2*r < dist z w)
    (hGood : ShortcutRightGood (fun a => ν.real (D.limitPair z w a)) r) :
    WeaklyCalibratedBit (fun n => siteLaw (p (R n))) ν (fun n => E.encode (R n))
      (fun n => fullPlaneDiskPairTest (R n) r z w) (D.limitPair z w r) := by
  let A := closedBall z r
  let B := closedBall w r
  have hL : D.hits (interior A) (interior B) = D.limitPair z w r := by
    change D.hits (interior (closedBall z r)) (interior (closedBall w r)) = _
    rw [interior_closedBall z hr.ne', interior_closedBall w hr.ne']
    rfl
  rw [← hL]
  apply weaklyCalibratedBit_shortcutConnection E hR straighten hq hq₁ hC hβ raw ν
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
  obtain ⟨W, hW, hBox⟩ := eventual_shortcutConnection_bounded_window p hW₀ hWA hWB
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

#print axioms weaklyCalibratedBit_locatedDiskArm
#print axioms weaklyCalibratedBit_fullPlaneDiskPair

end KiwiLean.R404.Triangular

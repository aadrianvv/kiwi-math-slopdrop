import KiwiLean.R404.ShortcutPauseModulus

/-! R404 SHORTCUTS §4: actual marked polygonal paths lie in one
compact spatial ball, preserve their endpoints, and have a
mesh-independent modulus for each fixed selected scale. -/

noncomputable section

open Set Filter Function
open scoped BigOperators Classical Topology

namespace KiwiLean.R404

theorem pausedPolygonalPath_initial {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ → X) (n : ℕ) {w : ℕ → ℝ} {τ : ℝ} (hw : ∀ i, 0 ≤ w i) (hτ : 0 < τ) :
    pausedPolygonalPath p n w τ 0 = p 0 := by
  unfold pausedPolygonalPath
  have H (j : ℕ) : 0 ≤ pauseDeparture w τ j := by
    have hh := (pauseArrival_strictMono hw hτ).monotone (Nat.zero_le j)
    rw [pauseArrival_zero] at hh
    exact hh.trans (le_add_of_nonneg_right (hw j))
  simp only [pauseRamp_zero_of_le hτ (H _),zero_smul,Finset.sum_const_zero,add_zero]

theorem pausedPolygonalPath_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ → X) {n : ℕ} {w : ℕ → ℝ} {τ t B : ℝ} (hw : ∀ i, 0 ≤ w i) (hτ : 0 < τ)
    (ht : 0 ≤ t) (hB : ∀ i ≤ n, ‖p i‖ ≤ B) :
    ‖pausedPolygonalPath p n w τ t‖ ≤ B := by
  let i := pauseKnotIndex w τ n t
  have hi : i ≤ n := pauseKnotIndex_le w τ n t
  have ha : pauseArrival w τ i ≤ t := pauseKnotIndex_arrived ht
  rcases hi.lt_or_eq with hI|hI
  · rw [pausedPolygonalPath_at_edge p hw hτ hI ha (pauseKnotIndex_next_not_arrived hI).le]
    let r := pauseRamp w τ i t
    change ‖p i+r • (p (i+1)-p i)‖ ≤ B
    have hr : 0 ≤ r := pauseRamp_nonneg _ _ _ _
    have hr' : r ≤ 1 := pauseRamp_le_one _ _ _ _
    rw [show p i+r • (p (i+1)-p i) = (1-r) • p i+r • p (i+1) by
      rw [smul_sub,sub_smul,one_smul]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr'),
      abs_of_nonneg hr]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hB i hi) (sub_nonneg.mpr hr'))
      (mul_le_mul_of_nonneg_left (hB (i+1) (Nat.succ_le_of_lt hI)) hr)).trans (by ring_nf; exact le_rfl)
  · rw [hI] at ha
    rw [pausedPolygonalPath_after_arrival p n hw hτ ha]
    exact hB n le_rfl

def markedTravelTime (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹

theorem markedTravelTime_pos (n : ℕ) : 0 < markedTravelTime n := by unfold markedTravelTime; positivity

theorem marked_arrival_le_three {X : Type*} [PseudoMetricSpace X]
    (p : ℕ → X) (n J : ℕ) (a : ℕ → ℝ) (N : ℕ → ℕ)
    (hN : ∀ j < J, shortcutPackingCount p (n+1) (a j) ≤ N j) :
    pauseArrival (shortcutPauseWeights p n J a N) (markedTravelTime n) n ≤ 3 := by
  let w := shortcutPauseWeights p n J a N
  have hTotal : (∑ i ∈ Finset.range (n+1), w i) ≤ 2 :=
    shortcutPauseWeights_total_le_two p n J a N hN
  have hSum : (∑ i ∈ Finset.range n, w i) ≤ 2 := by
    rw [Finset.sum_range_succ] at hTotal
    linarith only [hTotal,shortcutPauseWeights_nonneg p n J a N n]
  have hTravel : (n : ℝ)*markedTravelTime n ≤ 1 := by
    unfold markedTravelTime
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr (by simp)
  have he : pauseArrival w (markedTravelTime n) n =
      (∑ j ∈ Finset.range n, w j)+(n : ℝ)*markedTravelTime n := by
    rw [pauseArrival,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  change pauseArrival w (markedTravelTime n) n ≤ 3
  rw [he]
  linarith only [hTravel,hSum]

def markedPolygonalPath {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ → X) (n J : ℕ) (a : ℕ → ℝ) (N : ℕ → ℕ) (t : ℝ) : X :=
  pausedPolygonalPath p n (shortcutPauseWeights p n J a N) (markedTravelTime n) t

theorem markedPolygonalPath_end {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ → X) (n J : ℕ) (a : ℕ → ℝ) (N : ℕ → ℕ)
    (hN : ∀ j < J, shortcutPackingCount p (n+1) (a j) ≤ N j) :
    markedPolygonalPath p n J a N 3 = p n :=
  pausedPolygonalPath_after_arrival p n (shortcutPauseWeights_nonneg p n J a N) (markedTravelTime_pos n)
    (marked_arrival_le_three p n J a N hN)

theorem markedPolygonalPath_modulus {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ → X) (n J : ℕ) (a : ℕ → ℝ) (N : ℕ → ℕ) {j : ℕ}
    (hj : j < J) (ha : 0 < a j) (hStep : ∀ i < n, dist (p i) (p (i+1)) ≤ a j)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hTime : |s-t| < (1/2 : ℝ)^j/(2*(N j : ℝ)+2)) :
    dist (markedPolygonalPath p n J a N s) (markedPolygonalPath p n J a N t) ≤ 5*a j :=
  pausedPolygonalPath_modulus_of_mark_pauses p (shortcutPauseWeights_nonneg p n J a N) (markedTravelTime_pos n)
    ha hStep (fun _ hi => shortcutPauseWeights_of_mark p n J a N hj hi) hs ht hTime

#print axioms marked_arrival_le_three
#print axioms markedPolygonalPath_end
#print axioms markedPolygonalPath_modulus

end KiwiLean.R404

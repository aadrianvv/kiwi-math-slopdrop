import KiwiLean.R404.ShortcutGreedyMarks
import KiwiLean.R404.ShortcutPauseInterpolation

/-! R404 SHORTCUTS §4: explicit uniform modulus from the marked
pauses, and a common upper bound for the total traversal time
under the wide-packet caps. -/

noncomputable section

open Set Filter Function
open scoped BigOperators Classical Topology List

namespace KiwiLean.R404

theorem pausedPolygonalPath_modulus_of_mark_pauses {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ → X) {n : ℕ} {w : ℕ → ℝ} {τ a m : ℝ} (hw : ∀ i, 0 ≤ w i) (hτ : 0 < τ)
    (ha : 0 < a) (hStep : ∀ i < n, dist (p i) (p (i+1)) ≤ a)
    (hPause : ∀ i ∈ shortcutGreedyMarks p a n, m ≤ w i)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hTime : |s-t| < m) :
    dist (pausedPolygonalPath p n w τ s) (pausedPolygonalPath p n w τ t) ≤ 5*a := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm]
    exact this ht hs (by rwa [abs_sub_comm]) (le_of_not_ge hst)
  let i := pauseKnotIndex w τ n s
  let j := pauseKnotIndex w τ n t
  have hi : i ≤ n := pauseKnotIndex_le _ _ _ _
  have hj : j ≤ n := pauseKnotIndex_le _ _ _ _
  have hij : i ≤ j := pauseKnotIndex_mono hs hst
  by_contra! hFar
  have hA := pausedPolygonalPath_distance_to_knot p hw hτ hs ha.le hStep
  have hB := pausedPolygonalPath_distance_to_knot p hw hτ ht ha.le hStep
  change dist (pausedPolygonalPath p n w τ s) (p i) ≤ a at hA
  change dist (pausedPolygonalPath p n w τ t) (p j) ≤ a at hB
  have hD₁ := dist_triangle (pausedPolygonalPath p n w τ s) (p i) (pausedPolygonalPath p n w τ t)
  have hD₂ := dist_triangle (p i) (p j) (pausedPolygonalPath p n w τ t)
  rw [dist_comm (p j) (pausedPolygonalPath p n w τ t)] at hD₂
  have hD : 3*a < dist (p i) (p j) := by linarith only [hFar,hA,hB,hD₁,hD₂]
  have hij' : i < j := by
    by_contra! hn
    have H := le_antisymm hij hn
    rw [H,dist_self] at hD
    linarith only [hD,ha]
  obtain ⟨k,hk,hik,hkj⟩ := exists_interior_greedy_mark_of_far_pair p ha hij' hj hStep hD
  have hMono := (pauseArrival_strictMono hw hτ).monotone
  have hs' : s < pauseArrival w τ k := (pauseKnotIndex_next_not_arrived (hij'.trans_le hj)).trans_le
    (hMono (Nat.succ_le_of_lt hik))
  have ht' : pauseArrival w τ (k+1) ≤ t := (hMono (Nat.succ_le_of_lt hkj)).trans (pauseKnotIndex_arrived ht)
  rw [pauseArrival_succ,pauseDeparture] at ht'
  rw [abs_of_nonpos (sub_nonpos.mpr hst)] at hTime
  linarith only [hs',ht',hTime,hPause k hk,hτ]

def shortcutPauseWeights {X : Type*} [PseudoMetricSpace X] (path : ℕ → X) (n J : ℕ)
    (a : ℕ → ℝ) (N : ℕ → ℕ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J, if i ∈ shortcutGreedyMarks path (a j) n then (1/2 : ℝ)^j/(2*(N j : ℝ)+2) else 0

theorem shortcutPauseWeights_nonneg {X : Type*} [PseudoMetricSpace X] (path : ℕ → X) (n J : ℕ)
    (a : ℕ → ℝ) (N : ℕ → ℕ) (i : ℕ) : 0 ≤ shortcutPauseWeights path n J a N i := by
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · positivity
  · exact le_rfl

theorem shortcutPauseWeights_of_mark {X : Type*} [PseudoMetricSpace X] (path : ℕ → X) (n J : ℕ)
    (a : ℕ → ℝ) (N : ℕ → ℕ) {i j : ℕ} (hj : j < J)
    (hi : i ∈ shortcutGreedyMarks path (a j) n) :
    (1/2 : ℝ)^j/(2*(N j : ℝ)+2) ≤ shortcutPauseWeights path n J a N i := by
  unfold shortcutPauseWeights
  have H := Finset.single_le_sum (f := fun k =>
    if i ∈ shortcutGreedyMarks path (a k) n then (1/2 : ℝ)^k/(2*(N k : ℝ)+2) else 0)
    (s := Finset.range J) (fun k _ => by split_ifs <;> positivity) (Finset.mem_range.mpr hj)
  simpa only [hi,ite_true] using H

theorem shortcutPauseWeights_total_le_two {X : Type*} [PseudoMetricSpace X] (path : ℕ → X) (n J : ℕ)
    (a : ℕ → ℝ) (N : ℕ → ℕ) (hN : ∀ j < J, shortcutPackingCount path (n+1) (a j) ≤ N j) :
    ∑ i ∈ Finset.range (n+1), shortcutPauseWeights path n J a N i ≤ 2 := by
  have hg (j : ℕ) (hj : j < J) :
      ∑ i ∈ Finset.range (n+1), (if i ∈ shortcutGreedyMarks path (a j) n then (1/2 : ℝ)^j/(2*(N j : ℝ)+2) else 0)
        ≤ (1/2 : ℝ)^j := by
    let L := shortcutGreedyMarks path (a j) n
    have hFilter : (Finset.range (n+1)).filter (· ∈ L) = L.toFinset := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range,List.mem_toFinset,Nat.lt_succ_iff]
      exact ⟨fun h => h.2,fun hi => ⟨(shortcutGreedyMarks_bounds path (a j) n).2.1 i hi,hi⟩⟩
    have hNodup : L.Nodup := (shortcutGreedyMarks_bounds path (a j) n).2.2.imp (fun h => ne_of_gt h)
    have hSize : L.length ≤ 2*N j+1 :=
      (shortcutGreedyMarks_count_le path (a j) n).trans (by have H := hN j hj; omega)
    rw [← Finset.sum_filter,hFilter,Finset.sum_const,List.toFinset_card_of_nodup hNodup,nsmul_eq_mul]
    have hL : (L.length : ℝ) ≤ 2*(N j : ℝ)+2 := by
      exact_mod_cast hSize.trans (Nat.le_succ _)
    have hD : 0 < 2*(N j : ℝ)+2 := by positivity
    calc
      _ ≤ (2*(N j : ℝ)+2)*((1/2 : ℝ)^j/(2*(N j : ℝ)+2)) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
      _ = _ := by field_simp [hD.ne']
  have hGeo (j : ℕ) : ∑ i ∈ Finset.range j, (1/2 : ℝ)^i = 2*(1-(1/2 : ℝ)^j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
  unfold shortcutPauseWeights
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum (fun j hj => hg j (Finset.mem_range.mp hj))).trans (by rw [hGeo]; linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) J])

#print axioms pausedPolygonalPath_modulus_of_mark_pauses
#print axioms shortcutPauseWeights_total_le_two

end KiwiLean.R404

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Data.Nat.Find

/-! R404 SHORTCUTS §4: explicit continuous parametrization of a
polygonal path with prescribed pauses. Each edge has one common
positive travel time, so all timings and pointwise approximations
are expressed by finite sums of clipped ramps. -/

noncomputable section

open Set Filter Function
open scoped BigOperators Classical Topology

namespace KiwiLean.R404

def pauseArrival (w : ℕ → ℝ) (τ : ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, (w j+τ)

def pauseDeparture (w : ℕ → ℝ) (τ : ℝ) (i : ℕ) : ℝ := pauseArrival w τ i+w i

theorem pauseArrival_zero (w : ℕ → ℝ) (τ : ℝ) : pauseArrival w τ 0 = 0 := by simp [pauseArrival]

theorem pauseArrival_succ (w : ℕ → ℝ) (τ : ℝ) (i : ℕ) :
    pauseArrival w τ (i+1) = pauseDeparture w τ i+τ := by
  rw [pauseArrival,Finset.sum_range_succ,pauseDeparture,← add_assoc]
  rfl

theorem pauseArrival_strictMono {w : ℕ → ℝ} {τ : ℝ} (hw : ∀ i, 0 ≤ w i) (hτ : 0 < τ) :
    StrictMono (pauseArrival w τ) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [pauseArrival_succ,pauseDeparture]
  linarith only [hw i,hτ]

def pauseRamp (w : ℕ → ℝ) (τ : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  min 1 (max 0 ((t-pauseDeparture w τ i)/τ))

theorem pauseRamp_nonneg (w : ℕ → ℝ) (τ : ℝ) (i : ℕ) (t : ℝ) : 0 ≤ pauseRamp w τ i t :=
  le_min zero_le_one (le_max_left _ _)

theorem pauseRamp_le_one (w : ℕ → ℝ) (τ : ℝ) (i : ℕ) (t : ℝ) : pauseRamp w τ i t ≤ 1 :=
  min_le_left _ _

theorem pauseRamp_zero_of_le {w : ℕ → ℝ} {τ : ℝ} (hτ : 0 < τ) {i : ℕ} {t : ℝ}
    (ht : t ≤ pauseDeparture w τ i) : pauseRamp w τ i t = 0 := by
  unfold pauseRamp
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hτ.le),min_eq_right zero_le_one]

theorem pauseRamp_one_of_arrived {w : ℕ → ℝ} {τ : ℝ} (hτ : 0 < τ) {i : ℕ} {t : ℝ}
    (ht : pauseArrival w τ (i+1) ≤ t) : pauseRamp w τ i t = 1 := by
  rw [pauseArrival_succ] at ht
  have H : 1 ≤ (t-pauseDeparture w τ i)/τ := (le_div_iff₀ hτ).mpr (by linarith only [ht])
  unfold pauseRamp
  rw [max_eq_right (zero_le_one.trans H),min_eq_left H]

def pausedPolygonalPath {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ → X) (n : ℕ) (w : ℕ → ℝ) (τ t : ℝ) : X :=
  p 0 + ∑ i ∈ Finset.range n, pauseRamp w τ i t • (p (i+1)-p i)

theorem continuous_pausedPolygonalPath {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ → X) (n : ℕ) (w : ℕ → ℝ) (τ : ℝ) :
    Continuous (pausedPolygonalPath p n w τ) := by
  unfold pausedPolygonalPath
  apply continuous_const.add
  apply continuous_finsetSum
  intro i _
  exact (continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))).smul continuous_const

private theorem telescoping_vertices {X : Type*} [AddCommGroup X] (p : ℕ → X) (n : ℕ) :
    ∑ i ∈ Finset.range n, (p (i+1)-p i) = p n-p 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    abel

theorem pausedPolygonalPath_at_edge {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ → X) {n : ℕ} {w : ℕ → ℝ} {τ t : ℝ} (hw : ∀ i, 0 ≤ w i) (hτ : 0 < τ)
    {i : ℕ} (hi : i < n) (ht₁ : pauseArrival w τ i ≤ t) (ht₂ : t ≤ pauseArrival w τ (i+1)) :
    pausedPolygonalPath p n w τ t = p i+pauseRamp w τ i t • (p (i+1)-p i) := by
  let F (i : ℕ) := pauseRamp w τ i t • (p (i+1)-p i)
  have hMono := (pauseArrival_strictMono hw hτ).monotone
  have h0 (j : ℕ) (hj : i < j) : F j = 0 := by
    have H := ht₂.trans (hMono (Nat.succ_le_of_lt hj))
    unfold F
    rw [pauseRamp_zero_of_le hτ (H.trans (le_add_of_nonneg_right (hw j))),zero_smul]
  have h1 (j : ℕ) (hj : j < i) : F j = p (j+1)-p j := by
    unfold F
    rw [pauseRamp_one_of_arrived hτ ((hMono (Nat.succ_le_of_lt hj)).trans ht₁),one_smul]
  have hm : Finset.range (i+1) ⊆ Finset.range n := Finset.range_mono (Nat.succ_le_of_lt hi)
  have hSum : (∑ j ∈ Finset.range n, F j) = ∑ j ∈ Finset.range (i+1), F j :=
    (Finset.sum_subset hm (fun j _ hj => h0 j (lt_of_not_ge (fun H => hj
      (Finset.mem_range.mpr (Nat.lt_succ_of_le H)))))).symm
  have hPrefix : (∑ j ∈ Finset.range i, F j) = p i-p 0 :=
    (Finset.sum_congr rfl fun j hj => h1 j (Finset.mem_range.mp hj)).trans (telescoping_vertices p i)
  change p 0 + ∑ j ∈ Finset.range n, F j = p i+F i
  rw [hSum,Finset.sum_range_succ,hPrefix]
  abel

theorem pausedPolygonalPath_after_arrival {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ → X) (n : ℕ) {w : ℕ → ℝ} {τ t : ℝ} (hw : ∀ i, 0 ≤ w i) (hτ : 0 < τ)
    (ht : pauseArrival w τ n ≤ t) : pausedPolygonalPath p n w τ t = p n := by
  have hsum : (∑ i ∈ Finset.range n, pauseRamp w τ i t • (p (i+1)-p i)) = p n-p 0 := by
    rw [← telescoping_vertices]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := (pauseArrival_strictMono hw hτ).monotone (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    rw [pauseRamp_one_of_arrived hτ (h.trans ht),one_smul]
  rw [pausedPolygonalPath,hsum]
  abel

def pauseKnotIndex (w : ℕ → ℝ) (τ : ℝ) (n : ℕ) (t : ℝ) : ℕ :=
  Nat.findGreatest (fun i => pauseArrival w τ i ≤ t) n

theorem pauseKnotIndex_le (w : ℕ → ℝ) (τ : ℝ) (n : ℕ) (t : ℝ) :
    pauseKnotIndex w τ n t ≤ n := Nat.findGreatest_le _

theorem pauseKnotIndex_arrived {w : ℕ → ℝ} {τ : ℝ} {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    pauseArrival w τ (pauseKnotIndex w τ n t) ≤ t := by
  exact Nat.findGreatest_spec (P := fun i => pauseArrival w τ i ≤ t) (Nat.zero_le n)
    (by simpa only [pauseArrival_zero] using ht)

theorem pauseKnotIndex_next_not_arrived {w : ℕ → ℝ} {τ : ℝ} {n : ℕ} {t : ℝ}
    (h : pauseKnotIndex w τ n t < n) : t < pauseArrival w τ (pauseKnotIndex w τ n t+1) := by
  by_contra! hh
  have H := Nat.le_findGreatest (P := fun i => pauseArrival w τ i ≤ t) (Nat.succ_le_of_lt h) hh
  exact (Nat.not_succ_le_self _) H

theorem pauseKnotIndex_mono {w : ℕ → ℝ} {τ : ℝ} {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    pauseKnotIndex w τ n s ≤ pauseKnotIndex w τ n t :=
  Nat.le_findGreatest (P := fun i => pauseArrival w τ i ≤ t) (pauseKnotIndex_le _ _ _ _)
    ((pauseKnotIndex_arrived hs).trans h)

theorem pausedPolygonalPath_distance_to_knot {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℕ → X) {n : ℕ} {w : ℕ → ℝ} {τ t h : ℝ} (hw : ∀ i, 0 ≤ w i) (hτ : 0 < τ)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (hStep : ∀ i < n, dist (p i) (p (i+1)) ≤ h) :
    dist (pausedPolygonalPath p n w τ t) (p (pauseKnotIndex w τ n t)) ≤ h := by
  let i := pauseKnotIndex w τ n t
  have hi : i ≤ n := pauseKnotIndex_le w τ n t
  have ha : pauseArrival w τ i ≤ t := pauseKnotIndex_arrived ht
  rcases hi.lt_or_eq with hI|hI
  · have hb := (pauseKnotIndex_next_not_arrived hI).le
    rw [pausedPolygonalPath_at_edge p hw hτ hI ha hb]
    change dist (p i+pauseRamp w τ i t • (p (i+1)-p i)) (p i) ≤ h
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pauseRamp_nonneg _ _ _ _),
      ← dist_eq_norm,dist_comm (p (i+1)) (p i)]
    exact (mul_le_mul_of_nonneg_right (pauseRamp_le_one _ _ _ _) dist_nonneg).trans (by simpa using hStep i hI)
  · change _ ≤ h
    change dist (pausedPolygonalPath p n w τ t) (p i) ≤ h
    rw [hI] at ha ⊢
    rw [pausedPolygonalPath_after_arrival p n hw hτ ha,dist_self]
    exact hh

#print axioms continuous_pausedPolygonalPath
#print axioms pausedPolygonalPath_distance_to_knot

end KiwiLean.R404

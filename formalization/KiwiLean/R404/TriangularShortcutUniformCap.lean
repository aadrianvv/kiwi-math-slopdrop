import KiwiLean.R404.TriangularShortcutPhysicalSegmentCount
import KiwiLean.R404.TriangularShortcutMeshPower
import Mathlib.Analysis.SpecificLimits.Basic

/-! R404 SHORTCUTS §3: choose one count cap uniformly for an
arbitrary family of paths/laws near a common macroscopic scale.
At fixed a, the grid cardinality is bounded independently of
the mesh and the literal bad-path probability tends below any
specified budget. -/

noncomputable section

open Set Relation Function SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical BigOperators Topology

namespace KiwiLean.R404.Triangular

def wideIntervalStep (R a : ℝ) : ℕ := ⌊R*a/32⌋₊

theorem eventual_physicalWideInterval_count_cap {σ : Type*}
    (p : σ → ℝ → Set.Icc (0 : ℝ) 1) {W a q ε : ℝ} (hW : 0 < W) (ha : 0 < a)
    (hq : 0 < q) (hq₁ : q ≤ 1) (hε : 0 < ε)
    (hC : ∀ j, ∀ᶠ R : ℝ in atTop, ∀ c : Site,
      q ≤ (siteLaw (p j R)).real (closedShortcutCircuit c (4*wideIntervalStep R a)))
    (hBK : ∀ j, ∀ᶠ R : ℝ in atTop, ∀ c : Site,
      ShortcutOpenCrossingBK (p j R) c (wideIntervalStep R a)) :
    ∃ n : ℕ, ∀ j, ∀ᶠ R : ℝ in atTop,
      (siteLaw (p j R)).real (manyPhysicalWideIntervals R W a n) ≤ ε := by
  let G := ⌈(384*W/a+3)^2⌉₊
  have ht : Tendsto (fun k : ℕ => (G : ℝ)*(1-q)^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ 1-q by linarith only [hq₁]) (show 1-q < 1 by linarith only [hq])).const_mul (G : ℝ)
  obtain ⟨k,hk⟩ := (ht.eventually (eventually_lt_nhds hε)).exists
  refine ⟨G*k,fun j => ?_⟩
  have hTa : Tendsto (fun R : ℝ => R*a) atTop atTop := by
    simpa only [mul_comm] using ((tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id :
      Tendsto (fun R : ℝ => a*R) atTop atTop)
  have hTW : Tendsto (fun R : ℝ => R*W) atTop atTop := by
    simpa only [mul_comm] using ((tendsto_const_mul_atTop_of_pos hW).mpr tendsto_id :
      Tendsto (fun R : ℝ => W*R) atTop atTop)
  filter_upwards [eventually_gt_atTop (0 : ℝ),hTa.eventually_ge_atTop (320 : ℝ),
    hTW.eventually_ge_atTop (1 : ℝ),hC j,hBK j] with R hR hRa hRW hClosed hDis
  let B := shortcutWindowCells R W
  let s := wideIntervalStep R a
  have hB : 2*R*W ≤ (B : ℝ) := Nat.le_ceil _
  have hB' : (B : ℝ) ≤ 3*(R*W) := by
    have H : (B : ℝ) < 2*R*W+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [H,hRW]
  have hs₀ : (s : ℝ) ≤ R*a/32 := Nat.floor_le (by positivity)
  have hs₁ : R*a/32 < (s : ℝ)+1 := Nat.lt_floor_add_one _
  have hs₂ : R*a/64 ≤ (s : ℝ) := by linarith only [hs₁,hRa]
  have hs : 5 ≤ s := by exact_mod_cast (show (5 : ℝ) ≤ (s : ℝ) by linarith only [hs₂,hRa])
  have hspos : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hRatio : (B : ℝ)/(s : ℝ) ≤ 192*W/a := by
    have H := mul_le_mul_of_nonneg_left hs₂ (show 0 ≤ 192*W/a by positivity)
    have hEq : 192*W/a*(R*a/64) = 3*(R*W) := by field_simp [ha.ne']; ring
    rw [hEq] at H
    exact (div_le_iff₀ hspos).mpr (hB'.trans H)
  have hDiv : ((B/s : ℕ) : ℝ) ≤ (B : ℝ)/(s : ℝ) :=
    (le_div_iff₀ hspos).2 (by exact_mod_cast Nat.div_mul_le_self B s)
  have hSize : ((2*(B/s+1)+1 : ℕ) : ℝ) ≤ 384*W/a+3 := by
    push_cast
    rw [show 384*W/a = 2*(192*W/a) by ring]
    linarith only [hDiv,hRatio]
  have hGN : (2*(B/s+1)+1)^2 ≤ G := by
    have H : ((2*(B/s+1)+1 : ℕ) : ℝ)^2 ≤ (384*W/a+3)^2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).2 hSize
    have HG : (384*W/a+3)^2 ≤ (G : ℝ) := Nat.le_ceil _
    exact_mod_cast H.trans HG
  have hP := measureReal_manyPhysicalWideIntervals_le (p j R) hR
    (show 2*(R*W) ≤ (B : ℝ) by linarith only [hB])
    (show 18*(s : ℝ) < R*a by linarith only [hs₀,hRa]) hs (Nat.mul_le_mul_right k hGN)
    (fun c => hClosed _) (fun c => hDis _)
  have hG' : ((2*(B/s+1)+1 : ℕ) : ℝ)^2 ≤ (G : ℝ) := by exact_mod_cast hGN
  exact hP.trans ((mul_le_mul_of_nonneg_right hG' (pow_nonneg (by linarith only [hq₁]) _)).trans hk.le)

#print axioms eventual_physicalWideInterval_count_cap

end KiwiLean.R404.Triangular

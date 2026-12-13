import KiwiLean.P9a.VisibleShell
import KiwiLean.P9a.PayloadAlgebra
import KiwiLean.P9a.DyadicSum

/-! Scale separation and per-scale estimates. -/
namespace KiwiLean.P9a.Geometry.Frame
open Set MeasureTheory Metric
noncomputable section

def scaleCost (d : ℕ) := 3 * Real.exp 1 * (2 * Real.exp 2) * layerCost d *
  ((d:ℝ)^2 / capRadius d)^2

variable {d : ℕ} {P : Poly d} (F : Frame P) (μ : Measure (Space d)) [μ.IsAddHaarMeasure]

theorem budget_sep (hd : 0 < d) (i j : ℕ) (h : i < j) :
    2 * F.budget μ (grain (capRadius d) j) ≤ F.budget μ (grain (capRadius d) i) := by
  let R := capRadius d
  have hr : 0 < R := cap_pos hd
  have he : 2 * grain R j ≤ grain R i := by
    have hh : grain R j ≤ grain R (i+1) :=
      div_le_div_of_nonneg_left hr.le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)
    rw [grain_succ] at hh
    linarith
  have hj := grain_pos hr j
  have hh : grain R j ≤ grain R i := by linarith
  have ha : 2 * aspect d R (grain R j) ≤ aspect d R (grain R i) := by
    unfold aspect
    rw [← mul_div_assoc, mul_comm 2, mul_assoc, mul_comm (grain R j)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hr.le
  unfold budget payload
  rw [← mul_div_assoc, mul_left_comm 2, ← mul_assoc 2]
  have hk : 0 ≤ μ.real (closedBall 0 1) := measureReal_nonneg
  have hv := F.volume_pos μ hd
  have hn : 0 ≤ aspect d R (grain R i) :=
    (aspect_bound (by exact_mod_cast hd) hr (grain_pos hr i) (grain_le hr i)).1.le
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul ha
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj.le hh d) hk)
      (mul_nonneg (pow_nonneg hj.le d) hk) hn) (by positivity)) hv.le

theorem cap_small (hd : 0 < d) : capRadius d ≤ 1 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [capRadius, div_le_iff₀ (by positivity)]
  nlinarith [one_le_pow₀ hd' (n := 2)]

variable {j : ℕ} {Q : Poly (j+1)}

set_option maxHeartbeats 600000 in
theorem scale_bound (G : Frame Q) (ν : Measure (Space (j+1))) [ν.IsAddHaarMeasure]
    {C a δ s : ℝ} {n : ZVec (j+1) → Space (j+1)} {U : Finset (ZVec (j+1))}
    (hs : 0 < s) (hs' : s ≤ capRadius (j+1))
    (hu : G.Assigned n U s) (he : U.Nonempty) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hg : a+δ ≤ exponent (j+1:ℕ))
    (h : ∀ T : Poly j, (T.vertices.card : ℝ) ≤ C * (T.pts.card : ℝ) ^ a) :
    (U.card : ℝ) ≤ C * scaleCost (j+1) * (Q.pts.card:ℝ)^exponent (j+1:ℕ) * (G.budget ν s)^(-δ) := by
  have hd : 0 < j+1 := Nat.succ_pos _
  have hL : (0:ℝ) < Q.pts.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨G.o, G.ho⟩)
  have hk : 0 < ν.real (closedBall 0 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos ν 0 zero_lt_one).ne'
      (isCompact_closedBall _ _).measure_ne_top
  have hB : 1 ≤ 2 * Real.exp 2 := one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_exp (by norm_num))
  have hv := G.volume_pos ν hd
  have hh := payload_bound hd (cap_pos hd) (cap_small hd) hs hL hB hv hk (G.volume_bound ν)
    (G.budget_one ν hd hs hs' hu he) (by
      unfold budget payload aspect
      rw [div_mul_cancel₀ _ hv.ne'])
    (show 0 ≤ C * layerCost (j+1) by unfold layerCost; positivity) hg
    (G.scale_shell ν hs hs' hu he hC ha ha' h)
  refine hh.trans_eq ?_
  unfold scaleCost
  ring

#print axioms budget_sep
#print axioms scale_bound
end
end KiwiLean.P9a.Geometry.Frame

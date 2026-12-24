import KiwiLean.R400.BECompactQuadrilateral
import Mathlib.Topology.Order.IntermediateValue

/-! The finite perimeter of the actual BE quadrilateral is ordered by a
continuous, injective real coordinate. The real vertices have coordinates
(0, 1, 2); the side rays continue to negative and greater-than-two values. -/
namespace KiwiLean.R400.BEPerimeterCoordinate
open Complex Set Function BECompactQuadrilateral
noncomputable section

def finiteBoundary : Set ℂ := {z |
  (z.re = 0 ∧ lowerHeight z.re ≤ z.im) ∨
  (0 ≤ z.re ∧ z.re ≤ 2 ∧ z.im = lowerHeight z.re) ∨
  (z.re = 2 ∧ lowerHeight z.re ≤ z.im)}

def height (z : ℂ) : ℝ := z.im - lowerHeight z.re

def coordinate (z : ℂ) : ℝ := z.re + (z.re - 1) * height z

theorem continuous_coordinate : Continuous coordinate := by
  unfold coordinate height lowerHeight
  fun_prop

theorem left {z : ℂ} (h : z.re = 0) : coordinate z = -height z := by
  unfold coordinate
  rw [h]
  ring

theorem bottom {z : ℂ} (h : z.im = lowerHeight z.re) : coordinate z = z.re := by
  simp [coordinate, height, h]

theorem right {z : ℂ} (h : z.re = 2) : coordinate z = 2 + height z := by
  unfold coordinate
  rw [h]
  ring

theorem reconstruct_re {z : ℂ} (h : z ∈ finiteBoundary) :
    z.re = max 0 (min 2 (coordinate z)) := by
  rcases h with ⟨hl, hw⟩ | ⟨hl, hr, hw⟩ | ⟨hr, hw⟩
  · rw [left hl, hl, max_eq_left]
    exact (min_le_right _ _).trans (neg_nonpos.mpr (sub_nonneg.mpr hw))
  · rw [bottom hw, min_eq_right hr, max_eq_right hl]
  · have hh : 0 ≤ height z := sub_nonneg.mpr hw
    rw [right hr, hr, min_eq_left (by linarith only [hh] : 2 ≤ 2 + height z), max_eq_right (by norm_num)]

theorem reconstruct_height {z : ℂ} (h : z ∈ finiteBoundary) :
    height z = max 0 (-coordinate z) + max 0 (coordinate z - 2) := by
  rcases h with ⟨hl, hw⟩ | ⟨hl, hr, hw⟩ | ⟨hr, hw⟩
  · have hp : 0 ≤ height z := sub_nonneg.mpr hw
    rw [left hl, neg_neg, max_eq_right hp, max_eq_left (by linarith only [hp] :
      -height z - 2 ≤ 0), add_zero]
  · rw [bottom hw, height, hw, sub_self, max_eq_left (neg_nonpos.mpr hl),
      max_eq_left (sub_nonpos.mpr hr), add_zero]
  · have hp : 0 ≤ height z := sub_nonneg.mpr hw
    rw [right hr, max_eq_left (by linarith only [hp] : -(2 + height z) ≤ 0)]
    have he : 2 + height z - 2 = height z := by ring
    rw [he, max_eq_right hp, zero_add]

theorem injectiveOn_coordinate : InjOn coordinate finiteBoundary := by
  intro z hz w hw h
  have re : z.re = w.re := by rw [reconstruct_re hz, reconstruct_re hw, h]
  have hh : height z = height w := by rw [reconstruct_height hz, reconstruct_height hw, h]
  apply Complex.ext re
  unfold height at hh
  rw [re] at hh
  linarith only [hh]

theorem strictMono_of_order_witness {f : ℝ → ℂ} (hc : Continuous f) (hi : Injective f)
    (hf : MapsTo f univ finiteBoundary) {x y : ℝ} (hxy : x < y)
    (hval : coordinate (f x) < coordinate (f y)) :
    StrictMono (coordinate ∘ f) := by
  have hi' : Injective (coordinate ∘ f) := fun x y h =>
    hi (injectiveOn_coordinate (hf (mem_univ x)) (hf (mem_univ y)) h)
  rcases (continuous_coordinate.comp hc).strictMono_of_inj hi' with hm | ha
  · exact hm
  · exact ((ha hxy).not_gt hval).elim

end
end KiwiLean.R400.BEPerimeterCoordinate

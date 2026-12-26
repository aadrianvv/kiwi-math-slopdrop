import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic
/-! Shells indexed by integer distance to the nearest end split into two
unit intervals contained in the original window, even at the last partial cell. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set
def endDepth (T x : ℝ) := min x (T-x)
def shellBase (T : ℝ) (j : ℕ) := min (j:ℝ) (T-1)
theorem endDepth_mem {T x : ℝ} (h : x∈Icc 0 T) : endDepth T x ∈ Icc 0 T :=
  ⟨le_min h.1 (sub_nonneg.mpr h.2),(min_le_left _ _).trans h.2⟩
theorem shell_base_good {T : ℝ} (h : 1≤T) (j : ℕ) : 0≤shellBase T j ∧ shellBase T j+1≤T :=
  ⟨le_min (Nat.cast_nonneg _) (sub_nonneg.mpr h),by
    have := min_le_right (j:ℝ) (T-1);unfold shellBase;linarith⟩
theorem shell_location {T x : ℝ} (hx : x∈Icc 0 T) {j : ℕ} (hj : ⌊x⌋₊=j) :
    x∈Icc (shellBase T j) (shellBase T j+1) := by
  have H := Nat.floor_le hx.1
  have K := Nat.lt_floor_add_one x
  rw [hj] at H K
  refine ⟨(min_le_left _ _).trans H,?_⟩
  rcases le_total (j:ℝ) (T-1) with h|h
  · simpa only [shellBase,min_eq_left h] using K.le
  · simpa only [shellBase,min_eq_right h,sub_add_cancel] using hx.2
theorem shell_left {T x : ℝ} (hx : x∈Icc 0 T) (left : x≤T-x) {j : ℕ} (hj : ⌊endDepth T x⌋₊=j) :
    x∈Icc (shellBase T j) (shellBase T j+1) :=
  shell_location hx (by simpa only [endDepth,min_eq_left left] using hj)
theorem shell_right {T x : ℝ} (hx : x∈Icc 0 T) (right : T-x≤x) {j : ℕ} (hj : ⌊endDepth T x⌋₊=j) :
    x∈Icc (T-shellBase T j-1) (T-shellBase T j-1+1) := by
  have H := shell_location (show T-x∈Icc 0 T from ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩)
    (show ⌊T-x⌋₊=j by simpa only [endDepth,min_eq_right right] using hj)
  exact ⟨by linarith [H.2],by linarith [H.1]⟩
#print axioms shell_location
#print axioms shell_right
end KiwiLean.R007.Gaussian

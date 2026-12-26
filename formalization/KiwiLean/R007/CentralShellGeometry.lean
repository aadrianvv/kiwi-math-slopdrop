import KiwiLean.R007.ShellGeometry
/-! Deleting the influence of a fixed local noise interval requires shells
around an arbitrary point of the window, not just shells from its ends. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set
def clampedBase (T a : ℝ) := max 0 (min a (T-1))
theorem clamped_good {T : ℝ} (h : 1≤T) (a : ℝ) :
    0≤clampedBase T a ∧ clampedBase T a+1≤T := by
  refine ⟨le_max_left _ _,?_⟩
  have K : clampedBase T a≤T-1 := max_le (by linarith) (min_le_right _ _)
  linarith
theorem clamped_cover {x T a : ℝ} (hx : x∈Icc 0 T) (h : x∈Icc a (a+1)) :
    x∈Icc (clampedBase T a) (clampedBase T a+1) := by
  refine ⟨max_le hx.1 ((min_le_left _ _).trans h.1),?_⟩
  have E : min a (T-1)≤clampedBase T a := le_max_right _ _
  rcases le_total a (T-1) with z|z
  · rw [min_eq_left z] at E;linarith [h.2]
  · rw [min_eq_right z] at E;linarith [hx.2]
theorem center_depth_mem {x s T : ℝ} (hx : x∈Icc 0 T) (hs : s∈Icc 0 T) :
    |x-s|∈Icc 0 T := ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [hs.2,hx.1],by linarith [hx.2,hs.1]⟩⟩
theorem center_left {x s T : ℝ} (hx : x∈Icc 0 T) (h : x≤s) {j : ℕ} (hj : ⌊|x-s|⌋₊=j) :
    x∈Icc (clampedBase T (s-j-1)) (clampedBase T (s-j-1)+1) := by
  have K := Nat.floor_le (abs_nonneg (x-s))
  have L := Nat.lt_floor_add_one |x-s|
  rw [hj,abs_of_nonpos (sub_nonpos.mpr h)] at K L
  apply clamped_cover hx
  constructor <;> linarith
theorem center_right {x s T : ℝ} (hx : x∈Icc 0 T) (h : s≤x) {j : ℕ} (hj : ⌊|x-s|⌋₊=j) :
    x∈Icc (clampedBase T (s+j)) (clampedBase T (s+j)+1) := by
  have K := Nat.floor_le (abs_nonneg (x-s))
  have L := Nat.lt_floor_add_one |x-s|
  rw [hj,abs_of_nonneg (sub_nonneg.mpr h)] at K L
  apply clamped_cover hx
  constructor <;> linarith
#print axioms clamped_cover
#print axioms center_left
#print axioms center_right
end KiwiLean.R007.Gaussian

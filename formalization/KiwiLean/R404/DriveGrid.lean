import KiwiLean.R404.DriveWindow

/-! Cover the compact time horizon by intervals of length two grid
steps. The polynomial number of tests is dominated by the exponential
barrier at diverging tilts. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

def cell (k i : ℕ) := (i:ℝ)/(k:ℝ)^2
def width (k : ℕ) := 1/(k:ℝ)^2

theorem grid_cover {T k : ℕ} (kp : 0 < k) {x y : ℝ} (xp : 0 ≤ x) (xt : x ≤ T)
    (yp : 0 ≤ y) (close : |x-y| ≤ width k) :
    ∃ i : Fin ((T+1)*k^2), x ∈ Icc (cell k i) (cell k i + 2*width k) ∧
      y ∈ Icc (cell k i) (cell k i + 2*width k) := by
  let z := min x y
  have p : 0 < (k:ℝ)^2 := by positivity
  have pos := mul_nonneg (le_min xp yp) p.le
  let i := ⌊z*(k:ℝ)^2⌋₊
  have lt : i < (T+1)*k^2 := by
    apply (Nat.floor_lt pos).mpr
    push_cast
    exact mul_lt_mul_of_pos_right ((min_le_left x y).trans_lt (by linarith)) p
  have lo : cell k i ≤ z := (div_le_iff₀ p).mpr (Nat.floor_le pos)
  have hi : z < cell k i + width k := by
    unfold cell width
    rw [← add_div,lt_div_iff₀ p]
    exact Nat.lt_floor_add_one _
  refine ⟨⟨i,lt⟩,⟨lo.trans (min_le_left _ _),?_⟩,lo.trans (min_le_right _ _),?_⟩
  · have l : x - width k ≤ z := le_min (sub_le_self _ (by unfold width; positivity))
      (by linarith [(abs_le.mp close).2])
    change x ≤ cell k i + _
    linarith
  have l : y - width k ≤ z := le_min (by linarith [(abs_le.mp close).1])
    (sub_le_self _ (by unfold width; positivity))
  change y ≤ cell k i + _
  linarith

def grid_cost (T : ℕ) (h : ℝ) (k : ℕ) :=
  (((T+1)*k^2:ℕ):ℝ) * (2 * Real.exp (-(k:ℝ)*(h/2)+65))

theorem grid_vanish (T : ℕ) {h : ℝ} (hp : 0 < h) :
    Tendsto (grid_cost T h) atTop (𝓝 0) := by
  have a := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (h/2) (by positivity)).comp
    tendsto_natCast_atTop_atTop
  have b := a.const_mul (((T:ℝ)+1)*2*Real.exp 65)
  rw [mul_zero] at b
  refine b.congr' (.of_forall fun k => ?_)
  simp only [Function.comp_apply,grid_cost,Real.exp_add]
  push_cast
  rw [Real.rpow_two]
  ring_nf

#print axioms grid_cover

end
end KiwiLean.R404.Triangular.Drive

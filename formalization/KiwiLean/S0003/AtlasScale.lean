import KiwiLean.S0003.CenterShift
import KiwiLean.S0003.AtlasIntegral
import KiwiLean.S0003.SurveyCriterion

/-! The exact centering fixes the product of the vacancy probability
and the inverse mesh volume, including the radius correction. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory Arrangement
open scoped Topology

def level (d : ℕ) (A r x : ℝ) := center d A r + x
def pitch (d : ℕ) (A r x c : ℝ) := c * r / level d A r x
def corrected (d : ℕ) (A r x ζ : ℝ) :=
  (1 - ζ / level d A r x) ^ (d - 2) * level d A r x

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ} {d : ℕ} {A c : ℝ}

theorem corrected_large (hd : 0 < d) (hr : Tendsto r l (𝓝[>] 0)) (A x ζ : ℝ) :
    Tendsto (fun i => corrected d A (r i) x ζ) l atTop := by
  have large := tendsto_atTop_add_const_right l x (center_large hd hr A)
  have shift := radius_shift (d-2) large ζ
  rw [tendsto_atTop]
  intro y
  let L : ℝ := -((d-2:ℕ):ℝ) * ζ - 1
  filter_upwards [large.eventually (eventually_ge_atTop (y - L)),
    shift.eventually (lt_mem_nhds (show L < -((d-2:ℕ):ℝ) * ζ by unfold L; linarith))]
    with i hi h
  change L < corrected d A (r i) x ζ - (center d A (r i) + x) at h
  change y - L ≤ center d A (r i) + x at hi
  linarith

theorem pitch_limit (hd : 0 < d) (hr : Tendsto r l (𝓝[>] 0)) (A x : ℝ) (cp : 0 < c) :
    Tendsto (fun i => pitch d A (r i) x c) l (𝓝[>] 0) := by
  have large := tendsto_atTop_add_const_right l x (center_large hd hr A)
  refine tendsto_nhdsWithin_iff.mpr ⟨((tendsto_nhdsWithin_iff.mp hr).1.const_mul c).div_atTop large,?_⟩
  filter_upwards [hr.eventually self_mem_nhdsWithin,large.eventually (eventually_gt_atTop 0)]
    with i hi h
  exact div_pos (mul_pos cp hi) h

theorem scale_limit (hd : 0 < d) (ha : 0 < A) (hr : Tendsto r l (𝓝[>] 0))
    (x ζ c : ℝ) :
    Tendsto (fun i => exp (-corrected d A (r i) x ζ) / pitch d A (r i) x c ^ d)
      l (𝓝 (exp (-x + ((d-2:ℕ):ℝ) * ζ) / A / c^d)) := by
  apply ((shifted_intensity hd ha hr x ζ (d-2)).div_const (c^d)).congr
  intro i
  simp only [corrected,pitch,level,div_pow,mul_pow,one_pow]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

end KiwiLean.S0003

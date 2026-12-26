import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Exact radial geometry of the shifted ball at the microscopic
vacancy scale. After projection onto a unit ray, q is the squared
transverse length and a the longitudinal displacement. -/
namespace KiwiLean.S0003
noncomputable section

def radialRoot (r δ a q : ℝ) : ℝ := δ*a + Real.sqrt (r^2-δ^2*q)

theorem radialRoot_error (r δ a q : ℝ) (hr : 0 < r)
    (hq : 0 ≤ q) (hdisc : 0 ≤ r^2-δ^2*q) :
    0 ≤ r+δ*a-radialRoot r δ a q ∧
      r+δ*a-radialRoot r δ a q ≤ δ^2*q/r := by
  let s := Real.sqrt (r^2-δ^2*q)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = r^2-δ^2*q := Real.sq_sqrt hdisc
  have hsle : s ≤ r := by
    have hh := mul_nonneg (sq_nonneg δ) hq
    by_contra! h
    nlinarith
  change 0 ≤ r+δ*a-(δ*a+s) ∧ r+δ*a-(δ*a+s) ≤ δ^2*q/r
  constructor
  · linarith
  · apply (le_div_iff₀ hr).mpr
    have hf := mul_nonneg (sub_nonneg.mpr hsle) hs
    nlinarith only [hs2,hf]

/-- Every ray point between zero and the outward endpoint lies in the
ball if the original center lies in that ball. -/
theorem ray_mem_ball_iff (r δ a q t : ℝ) (hdisc : 0 ≤ r^2-δ^2*q)
    (hcenter : (δ*a)^2+δ^2*q ≤ r^2) (ht : 0 ≤ t) :
    (t-δ*a)^2+δ^2*q ≤ r^2 ↔ t ≤ radialRoot r δ a q := by
  let s := Real.sqrt (r^2-δ^2*q)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = r^2-δ^2*q := Real.sq_sqrt hdisc
  have ha : δ*a ≤ s := by
    by_contra! h
    nlinarith
  have han : -s ≤ δ*a := by
    by_contra! h
    nlinarith
  change (t-δ*a)^2+δ^2*q ≤ r^2 ↔ t ≤ δ*a+s
  constructor
  · intro h
    by_contra! hnot
    nlinarith
  · intro h
    have hupper : t-δ*a ≤ s := by linarith
    have hlower : -s ≤ t-δ*a := by linarith
    have hf := mul_nonneg (sub_nonneg.mpr hupper) (show 0 ≤ s+(t-δ*a) by linarith)
    nlinarith

theorem microscopic_radial_error (ζ δ a q B : ℝ)
    (hq : 0 ≤ q) (hB : q ≤ B^2) (hr : 1/2 ≤ 1-ζ*δ)
    (hdisc : 0 ≤ (1-ζ*δ)^2-δ^2*q) :
    |radialRoot (1-ζ*δ) δ a q-(1-ζ*δ+δ*a)| ≤ 2*B^2*δ^2 := by
  have hp : 0 < 1-ζ*δ := by linarith
  obtain ⟨h0,h1⟩ := radialRoot_error (1-ζ*δ) δ a q hp hq hdisc
  have h2 : δ^2*q/(1-ζ*δ) ≤ 2*B^2*δ^2 := by
    apply (div_le_iff₀ hp).mpr
    have hq' := mul_le_mul_of_nonneg_left hB (sq_nonneg δ)
    have hmul := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*B^2*δ^2 by positivity)
    nlinarith only [hq',hmul]
  rw [abs_of_nonpos (by linarith : radialRoot (1-ζ*δ) δ a q-(1-ζ*δ+δ*a) ≤ 0)]
  linarith

#print axioms radialRoot_error
#print axioms ray_mem_ball_iff
#print axioms microscopic_radial_error
end
end KiwiLean.S0003

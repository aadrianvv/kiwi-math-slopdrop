import KiwiLean.R400.FixedOppositeCover
import KiwiLean.R400.FixedMarkedFactorization
import KiwiLean.R400.FixedPairDiameter

/-!
# Move a coincident 1-point to the negative real ray

The actual factorization has its simple zero at a and its double
1-point at b. In the antipodal case a = u r, b = −u r, precomposing
by the unit rotation u and taking the complement gives exactly the
normalized (2,1) orders. The rotation is undone on the whole disk.
-/

namespace KiwiLean.R400.FixedPairRotation

open Set Metric Complex
open scoped Topology ComplexConjugate
open FixedMarkedFactorization FixedOppositeCover FixedOppositeRemovableLift FixedPairDiameter

noncomputable section

theorem unit_direction {t : ℂ} (ht : t ≠ 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u * (‖t‖ : ℂ) = t := by
  have hn := norm_pos_iff.mpr ht
  refine ⟨t / (‖t‖ : ℂ), ?_, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn.ne')⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, div_self hn.ne']

theorem rotated_opposite {r : ℝ} {u : ℂ} {f U V : ℂ → ℂ}
    (rp : 0 < r) (r1 : r < 1) (unit : ‖u‖ = 1)
    (analytic : AnalyticOnNhd ℂ f unitDisk)
    (factors : SeparatedFactors 1 f (u*(r:ℂ)) (-(u*(r:ℂ))) (-(u*(r:ℂ))) U V) :
    Pair r (fun z => 1 - f (u*z)) := by
  have nz : u ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  have maps {z : ℂ} (hz : z ∈ unitDisk) : u*z ∈ unitDisk := by
    rwa [mem_ball, dist_zero_right, norm_mul, unit, one_mul, ← dist_zero_right, ← mem_ball]
  have rot (z : ℂ) : AnalyticAt ℂ (fun w : ℂ => u*w) z := analyticAt_const.mul analyticAt_id
  have ana : AnalyticOnNhd ℂ (fun z => 1-f (u*z)) unitDisk :=
    fun z hz => analyticAt_const.sub ((analytic _ (maps hz)).comp (rot z))
  have pos : (r:ℂ) ∈ unitDisk := by
    rwa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos rp]
  have neg : -(r:ℂ) ∈ unitDisk := by
    rw [mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos rp]
    exact r1
  refine ⟨rp, r1, ana, ?_, ?_, ?_, ?_⟩
  · intro z hz h
    have e : (u*z - -(u*(r:ℂ))) * (u*z - -(u*(r:ℂ))) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_right (factors.VNotZero _ (maps hz))
      rw [← factors.atOne _ (maps hz)]
      exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm
    have eq := sub_eq_zero.mp (mul_self_eq_zero.mp e)
    rw [← mul_neg] at eq
    exact mul_left_cancel₀ nz eq
  · intro z hz h
    have e : f (u*z) = 0 := by linear_combination -h
    rw [factors.atZero _ (maps hz)] at e
    exact mul_left_cancel₀ nz
      (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (factors.UNotZero _ (maps hz))))
  · refine ((ana _ neg).analyticOrderAt_eq_natCast (n := 2)).mpr
      ⟨fun z => -(u^2 * V (u*z)), ?_, ?_, ?_⟩
    · exact (analyticAt_const.mul ((factors.VAnalytic _ (maps neg)).comp (rot _))).neg
    · exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 nz) (factors.VNotZero _ (maps neg)))
    · filter_upwards [isOpen_ball.mem_nhds neg] with z hz
      rw [smul_eq_mul]
      linear_combination -factors.atOne _ (maps hz)
  · refine (((ana _ pos).sub (analyticAt_const (v := (1:ℂ)))).analyticOrderAt_eq_natCast (n := 1)).mpr
      ⟨fun z => -(u * U (u*z)), ?_, ?_, ?_⟩
    · exact (analyticAt_const.mul ((factors.UAnalytic _ (maps pos)).comp (rot _))).neg
    · exact neg_ne_zero.mpr (mul_ne_zero nz (factors.UNotZero _ (maps pos)))
    · filter_upwards [isOpen_ball.mem_nhds pos] with z hz
      rw [Pi.sub_apply, smul_eq_mul]
      linear_combination -factors.atZero _ (maps hz)

theorem undo_rotation {u : ℂ} {f h : ℂ → ℂ} (unit : ‖u‖ = 1)
    (eq : EqOn (fun z => 1-f (u*z)) h unitDisk) :
    EqOn f (fun z => 1-h (u⁻¹*z)) unitDisk := by
  have nz : u ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  intro z hz
  have inside : u⁻¹*z ∈ unitDisk := by
    rwa [mem_ball, dist_zero_right, norm_mul, norm_inv, unit, inv_one, one_mul,
      ← dist_zero_right, ← mem_ball]
  have e := eq inside
  change 1 - f (u * (u⁻¹*z)) = h (u⁻¹*z) at e
  rw [mul_inv_cancel_left₀ nz] at e
  change f z = 1-h (u⁻¹*z)
  rw [← e, sub_sub_cancel]

/-- Rotate the second disk re-centering along the ray through the
first mark. The scalar identity is exactly the opposed distance. -/
theorem move_radius {r : ℝ} {u : ℂ} (rp : 0 < r) (r1 : r < 1) (unit : ‖u‖ = 1) :
    let k := u*(r:ℂ)
    let t := u*(opposedDistance r : ℂ)
    (t-k)/(1-conj k*t) = k := by
  have prod : conj u * u = 1 := by rw [mul_comm, mul_conj', unit]; norm_num
  have dr : (opposedDistance r : ℂ) = 2*(r:ℂ)/(1+(r:ℂ)^2) := by
    simp [opposedDistance]
  have dn : (1:ℂ)+(r:ℂ)^2 ≠ 0 := by exact_mod_cast (show (1:ℝ)+r^2 ≠ 0 by positivity)
  have rn : (1:ℂ)-(r:ℂ)^2 ≠ 0 := by
    exact_mod_cast (show (1:ℝ)-r^2 ≠ 0 by nlinarith)
  dsimp only
  rw [map_mul, conj_ofReal, mul_mul_mul_comm (conj u), prod, one_mul, dr]
  have denom : 1 - (r:ℂ)*(2*(r:ℂ)/(1+(r:ℂ)^2)) = (1-(r:ℂ)^2)/(1+(r:ℂ)^2) := by
    field_simp
    ring
  rw [denom, div_eq_iff (div_ne_zero rn dn)]
  field_simp
  ring

end
end KiwiLean.R400.FixedPairRotation

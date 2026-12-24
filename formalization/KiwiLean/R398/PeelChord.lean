import KiwiLean.R398.ArmDomain
import Mathlib.Analysis.Complex.MeanValue

/-!
# Chord estimates and short lifts

Small changes in a retained boundary point can be lifted modulo one
turn. Two nearby anchors in order pin the lift at every intermediate
point, even through a jump of a monotone correspondence.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary

open Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

abbrev direction := circleMap 0 1

theorem unit (x : ℝ) : ‖direction x‖ = 1 := by rw [direction,norm_circleMap_zero,abs_one]

theorem formula (x : ℝ) : direction x = Complex.exp (x * Complex.I) := by
  simp [direction,circleMap]

theorem periodic : Function.Periodic direction (2*π) := by
  intro t
  rw [formula,formula,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
  exact Complex.exp_mul_I_periodic t

theorem chord (x y : ℝ) : dist (direction x) (direction y) = 2*|sin ((x-y)/2)| := by
  have fact : direction x - direction y =
      (Complex.exp (Complex.I*((x-y:ℝ):ℂ)) - 1)*direction y := by
    rw [formula,formula,sub_mul,one_mul,← Complex.exp_add,Complex.ofReal_sub]
    ring_nf
  rw [dist_eq_norm,fact,norm_mul,unit,mul_one,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem upper (x y : ℝ) : dist (direction x) (direction y) ≤ |x-y| := by
  rw [chord]
  have h := abs_sin_le_abs (x := (x-y)/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith only [h]

theorem lower {x y : ℝ} (h : |x-y| ≤ π) : |x-y| ≤ 2 * dist (direction x) (direction y) := by
  rw [chord]
  have hs := mul_le_sin (by positivity : 0 ≤ |x-y|/2) (by linarith only [h])
  have half : (1:ℝ)/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos];linarith only [pi_le_four]
  have eq : sin (|x-y|/2) ≤ |sin ((x-y)/2)| := by
    rcases le_total 0 (x-y) with pos|neg
    · rw [abs_of_nonneg pos]
      exact le_abs_self _
    · rw [abs_of_nonpos neg,neg_div,sin_neg]
      exact neg_le_abs _
  linarith only [hs,eq,mul_le_mul_of_nonneg_right half (by positivity : 0 ≤ |x-y|/2)]

theorem lift (x y : ℝ) :
    ∃ k : ℤ, |x-k*(2*π)-y| ≤ 2*dist (direction x) (direction y) := by
  obtain ⟨k,⟨a,b⟩,_⟩ := existsUnique_sub_zsmul_mem_Ioc two_pi_pos (x-y) (-π)
  rw [zsmul_eq_mul] at a b
  refine ⟨k,?_⟩
  have l := lower (show |x-k*(2*π)-y| ≤ π by rw [abs_le];constructor <;> linarith)
  rwa [← zsmul_eq_mul,periodic.sub_zsmul_eq,zsmul_eq_mul] at l

theorem lift_match {a b : ℝ} {j k : ℤ} (ab : a ≤ b) (ba : b ≤ a + 2*π)
    (lo : a-j*(2*π) < b-k*(2*π)) (hi : b-k*(2*π) < a-j*(2*π)+2*π) : j = k := by
  rcases lt_trichotomy j k with lt|eq|gt
  · have le : (j:ℝ)+1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt lt
    linarith only [mul_le_mul_of_nonneg_right le two_pi_pos.le,ba,lo]
  · exact eq
  · have le : (k:ℝ)+1 ≤ j := by exact_mod_cast Int.add_one_le_of_lt gt
    linarith only [mul_le_mul_of_nonneg_right le two_pi_pos.le,ab,hi]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary

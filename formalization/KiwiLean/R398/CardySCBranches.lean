import KiwiLean.R398.PeelChord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Three Schwarz–Christoffel factors with fixed branches

For an angular prevertex a use the branch of
(1 - exp(-ia) z)^(-2/3) on the open unit disk. At the rest of the
closed disk the same branch is holomorphic on a neighborhood.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open Set Filter Metric Real Boundary
open scoped Topology
noncomputable section

def root (a : ℝ) (z : ℂ) := 1 - direction (-a) * z
def limb (a : ℝ) (z : ℂ) := (root a z) ^ ((-2/3:ℝ):ℂ)
def integrand (b c : ℝ) (z : ℂ) := limb 0 z * limb b z * limb c z

theorem dir_zero : direction 0 = 1 := by simp [formula]

theorem dir_add (a b : ℝ) : direction (a+b) = direction a * direction b := by
  rw [formula,formula,formula,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem dir_re (a : ℝ) : (direction a).re = cos a := by
  rw [formula,Complex.exp_re];simp

theorem dir_im (a : ℝ) : (direction a).im = sin a := by
  rw [formula,Complex.exp_im];simp

theorem root_dist (a : ℝ) (z : ℂ) : ‖root a z‖ = dist z (direction a) := by
  have eq : direction a * root a z = direction a - z := by
    rw [root,mul_sub,mul_one,← mul_assoc,← dir_add,add_neg_cancel,dir_zero,one_mul]
  rw [dist_comm,dist_eq_norm,← eq,norm_mul,unit,one_mul]

theorem root_slit {a : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1) (off : z ≠ direction a) :
    root a z ∈ Complex.slitPlane := by
  left
  have ne : 0 < ‖root a z‖ := by rw [root_dist];exact dist_pos.mpr off
  have eq : ‖root a z‖^2 = 1 - 2*(direction (-a)*z).re + ‖z‖^2 := by
    rw [root,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,
      one_mul,Complex.conj_re,← Complex.sq_norm,norm_mul,unit,one_mul];ring
  rw [root,Complex.sub_re,Complex.one_re]
  linarith only [sq_pos_of_pos ne,eq,pow_le_pow_left₀ (norm_nonneg z) hz 2]

theorem limb_regular {a : ℝ} {z : ℂ} (hz : root a z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (limb a) z :=
  (show DifferentiableAt ℂ (root a) z by unfold root;fun_prop).cpow_const hz

theorem limb_ball (a : ℝ) : DifferentiableOn ℂ (limb a) (ball 0 1) := by
  intro z hz
  rw [mem_ball,dist_zero_right] at hz
  exact (limb_regular (root_slit hz.le (by rintro rfl;rw [unit] at hz;exact hz.false))).differentiableWithinAt

theorem integrand_diff (b c : ℝ) : DifferentiableOn ℂ (integrand b c) (ball 0 1) :=
  ((limb_ball 0).mul (limb_ball b)).mul (limb_ball c)

theorem limb_near {a : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1) (off : z ≠ direction a) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (limb a) w := by
  have cont : Continuous (root a) := by unfold root;fun_prop
  exact (cont.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem
    (root_slit hz off))).mono (fun _ hw => limb_regular hw)

theorem integrand_near {b c : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1)
    (n₀ : z ≠ direction 0) (n₁ : z ≠ direction b) (n₂ : z ≠ direction c) :
    ∃ r : ℝ, 0 < r ∧ DifferentiableOn ℂ (integrand b c) (ball z r) := by
  have reg : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (integrand b c) w := by
    filter_upwards [limb_near hz n₀,limb_near hz n₁,limb_near hz n₂] with w a x y
    exact (a.mul x).mul y
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp reg
  exact ⟨r,rp,fun w hw => (sub hw).differentiableWithinAt⟩

theorem limb_norm (a : ℝ) (z : ℂ) : ‖limb a z‖ = dist z (direction a)^(-2/3:ℝ) := by
  rw [limb,Complex.norm_cpow_real,root_dist]

theorem limb_cube (a : ℝ) (z : ℂ) : ‖limb a z‖^3 = (dist z (direction a)^2)⁻¹ := by
  rw [limb_norm,← Real.rpow_mul_natCast dist_nonneg]
  norm_num

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! A holomorphic affine upper half-disk on the physical west wall of
the axial rhombus.  The *whole* real diameter lies strictly inside the
prescribed positive-length segment and the open upper half lies in
the true rhombus interior, independently of any conformal chart. -/
namespace KiwiLean.R404.Triangular.Drive.FlatTrace
open Set Metric Real
noncomputable section

def coordX (z:ℂ) := z.re - z.im/sqrt 3
def coordY (z:ℂ) := 2*z.im/sqrt 3
def westPatch (t:ℝ) (z:ℂ) : ℂ :=
  -1 + (⟨1/2,sqrt 3/2⟩:ℂ) * ((t:ℂ)-z)

theorem west_coordinates (t:ℝ) (z:ℂ) :
    coordX (westPatch t z) = -1+2*z.im/sqrt 3 ∧
    coordY (westPatch t z) = t-z.re-z.im/sqrt 3 := by
  have nn : sqrt 3≠0 := by positivity
  simp only [westPatch,coordX,coordY,Complex.add_re,Complex.add_im,Complex.neg_re,
    Complex.neg_im,Complex.one_re,Complex.one_im,neg_zero,zero_add,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub]
  constructor <;> field_simp [nn] <;> ring_nf
  norm_num [Real.sq_sqrt]
  ring

def radiusFor (u v : ℝ) := min (1/4) ((v-u)/8)

theorem west_patch_room {u v : ℝ} (_low : -1≤u) (long : u<v) (_high : v≤1) :
    0 < radiusFor u v ∧
    ∀ z ∈ ball (0:ℂ) (radiusFor u v),
      u<coordY (westPatch ((u+v)/2) z) ∧ coordY (westPatch ((u+v)/2) z)<v ∧
      (0≤z.im → |coordX (westPatch ((u+v)/2) z)|≤1) ∧
      (0<z.im → |coordX (westPatch ((u+v)/2) z)|<1) ∧
      (z.im=0 → coordX (westPatch ((u+v)/2) z) = -1) := by
  have rp : 0<radiusFor u v := lt_min (by norm_num) (by linarith)
  refine ⟨rp,?_⟩
  intro z hz
  have nr := mem_ball_zero_iff.mp hz
  have r1 := min_le_left (1/4:ℝ) ((v-u)/8)
  have r2 := min_le_right (1/4:ℝ) ((v-u)/8)
  change ‖z‖<min (1/4:ℝ) ((v-u)/8) at nr
  have sp : 0<sqrt 3 := by positivity
  have s1 : 1≤sqrt 3 := by norm_num
  have re := abs_le.mp (Complex.abs_re_le_norm z)
  have di : |z.im / sqrt 3| ≤ ‖z‖ := by
    rw [abs_div,abs_of_pos sp]
    exact (div_le_self (abs_nonneg _) s1).trans (Complex.abs_im_le_norm z)
  have ii := abs_le.mp di
  obtain ⟨X,Y⟩ := west_coordinates ((u+v)/2) z
  rw [X,Y,show 2*z.im/sqrt 3=2*(z.im/sqrt 3) by ring]
  refine ⟨by linarith,by linarith,?_,?_,?_⟩
  · intro non
    rw [abs_le]
    have := div_nonneg non sp.le
    constructor <;> linarith
  · intro pos
    rw [abs_lt]
    have := div_pos pos sp
    constructor <;> linarith
  intro zero
  simp [zero]

theorem west_patch_differentiable (t:ℝ) : Differentiable ℂ (westPatch t) := by
  unfold westPatch
  fun_prop

#print axioms west_coordinates
#print axioms west_patch_room
end
end KiwiLean.R404.Triangular.Drive.FlatTrace


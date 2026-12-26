import KiwiLean.R404.QuadDilation

/-! The two linear lattice coordinates control approximation
of a rescaled rhombus on both sides of its tile boundary. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Square
def axis (b : Bool) (x : Site) := if b then x.1 else x.2
def coord (b : Bool) (z : ℂ) :=
  if b then z.re-z.im/sqrt 3 else 2*z.im/sqrt 3

theorem center_coord (b : Bool) (x : Site) : coord b (center x) = axis b x := by
  have sp : 0 < sqrt 3 := by positivity
  cases b
  · change 2*(sqrt 3 * x.2/2)/sqrt 3 = (x.2:ℝ)
    field_simp
  change ((x.1:ℝ)+x.2/2)-(sqrt 3*x.2/2)/sqrt 3 = (x.1:ℝ)
  field_simp
  ring

theorem coord_scale (b : Bool) (z : ℂ) (t : ℝ) :
    coord b ((t:ℂ)*z) = t*coord b z := by
  cases b <;> simp [coord] <;> ring

theorem coord_sub (b : Bool) (z w : ℂ) :
    coord b (z-w) = coord b z - coord b w := by
  cases b <;> simp [coord] <;> ring

theorem coord_bound (b : Bool) (z : ℂ) : |coord b z| ≤ 2*‖z‖ := by
  have rp : 1 ≤ sqrt 3 := by norm_num
  have up : |z.im / sqrt 3| ≤ ‖z‖ := by
    rw [abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact (div_le_self (abs_nonneg _) rp).trans (Complex.abs_im_le_norm _)
  cases b
  · change |2*z.im/sqrt 3| ≤ _
    rw [mul_div_assoc,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  exact (abs_sub _ _).trans (by linarith [Complex.abs_re_le_norm z])

theorem coord_dist (b : Bool) (z w : ℂ) :
    |coord b z - coord b w| ≤ 2*dist z w := by
  rw [← coord_sub,dist_eq_norm]
  exact coord_bound _ _

def sites (n : ℕ) := {x : Site | ∀ b, |axis b x| ≤ (n:ℤ)}
def core (r : ℝ) := {z : ℂ | ∀ b, |coord b z| < r}

theorem core_open (r : ℝ) : IsOpen (core r) := by
  rw [core,Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun b => isOpen_lt ?_ continuous_const
  cases b <;> unfold coord <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> fun_prop

theorem tile_coord {z : ℂ} {x : Site} (m : z ∈ tile x) (b : Bool) :
    |coord b z - (axis b x:ℝ)| ≤ 2 := by
  rw [← center_coord]
  exact (coord_dist b _ _).trans (by linarith only [tile_bound m])

#print axioms tile_coord
end Square

end
end KiwiLean.R404.Triangular.QuadLimit

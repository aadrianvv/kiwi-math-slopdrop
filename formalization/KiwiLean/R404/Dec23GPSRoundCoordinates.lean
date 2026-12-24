import KiwiLean.R398.ArmDomain
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

noncomputable section
open Real Set Function Filter MeasureTheory
open scoped ENNReal Topology Classical
namespace KiwiLean.R404.Triangular.GPSLocal.Absolute
open KiwiLean.R398.Arm

def cell (d:ℝ) (u:ℂ):Site:=(⌊u.re/d⌋,⌊u.im/d⌋)
def gridPoint (d:ℝ) (i:Site):ℂ:=⟨d*(i.1:ℝ),d*(i.2:ℝ)⟩
def atMesh (R:ℝ) (x:Site):ℂ:=R⁻¹ • center x
def phase (e R:ℝ) (x:Site):ℂ:=R • gridPoint (e/64) (cell (e/64) (atMesh R x))
def offset (e R:ℝ) (x:Site):ℂ:=center x-phase e R x

private theorem abs_round {d:ℝ} (dp:0<d) (u:ℝ): |u-d*(⌊u/d⌋:ℝ)|≤d:=by
  have a:= (le_div_iff₀ dp).mp (Int.floor_le (u/d))
  have b:= (div_lt_iff₀ dp).mp (Int.lt_floor_add_one (u/d))
  rw [abs_of_nonneg (by linarith only [a]:0≤u-d*(⌊u/d⌋:ℝ))]
  linarith only [b]

theorem grid_error {d:ℝ} (dp:0<d) (u:ℂ): ‖u-gridPoint d (cell d u)‖≤2*d:=by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |u.re-d*(⌊u.re/d⌋:ℝ)|+|u.im-d*(⌊u.im/d⌋:ℝ)|≤2*d
  exact (add_le_add (abs_round dp _) (abs_round dp _)).trans_eq (two_mul d).symm

theorem phase_error {e R:ℝ} (ep:0<e) (rp:0<R) (x:Site): ‖offset e R x‖≤e*R/32:=by
  have E:offset e R x=R • (atMesh R x-gridPoint (e/64) (cell (e/64) (atMesh R x))):=by
    simp [offset,phase,atMesh,smul_sub,rp.ne']
  rw [E,norm_smul,Real.norm_eq_abs,abs_of_pos rp]
  exact (mul_le_mul_of_nonneg_left (grid_error (show 0<e/64 by positivity) (atMesh R x)) rp.le).trans_eq (by ring)


#print axioms phase_error
end KiwiLean.R404.Triangular.GPSLocal.Absolute

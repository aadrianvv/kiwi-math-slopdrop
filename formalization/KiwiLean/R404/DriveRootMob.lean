import KiwiLean.R398.CardySCBranches
import KiwiLean.R398.PeelBoundaryCircle
import KiwiLean.R404.TileMobius

/-! The elementary automorphism used for changing the physical
root extends to the closed disk. Its boundary action has a single
continuous argument correction. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric Boundary
namespace Recenter

open SC TileDomain.Mapping
open scoped ComplexConjugate
variable {a z d : ℂ}

theorem slit (small : ‖a‖ < 1) (bound : ‖z‖ ≤ 1) : 1-conj a*z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [Complex.sub_re,Complex.one_re,sub_pos]
  apply (Complex.re_le_norm _).trans_lt
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) bound).trans_lt small

theorem denom (small : ‖a‖ < 1) (bound : ‖z‖ ≤ 1) : 1-conj a*z ≠ 0 :=
  Complex.slitPlane_ne_zero (slit small bound)

theorem mob_cont (small : ‖a‖ < 1) :
    ContinuousOn (mob a) (closedBall 0 1) :=
  (continuousOn_id.sub continuousOn_const).div
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
    (fun _ hz => denom small (mem_closedBall_zero_iff.mp hz))

theorem mob_back (small : ‖a‖ < 1) (bound : ‖z‖ ≤ 1) :
    mob (-a) (mob a z) = z := by
  have p := denom small bound
  have q := denom small small.le
  have eq : 1-conj (-a)*mob a z = (1-conj a*a)/(1-conj a*z) := by
    rw [map_neg,mob]
    field_simp
    ring
  rw [mob,eq,div_eq_iff (div_ne_zero q p),mob,sub_neg_eq_add,div_add' _ _ _ p,
    ← mul_div_assoc]
  congr 1
  ring

def phase (a z : ℂ) := -2*Complex.arg (1-conj a*z)

theorem polar (x : ℂ) : (‖x‖:ℂ)*direction x.arg = x := by
  rw [formula]
  exact Complex.norm_mul_exp_arg_mul_I x

theorem circle (small : ‖a‖ < 1) (unit : ‖z‖ = 1) :
    mob a z = z*direction (phase a z) := by
  let w := 1-conj a*z
  have p : w ≠ 0 := denom small unit.le
  have e : z-a = z*conj w := by
    unfold w
    rw [map_sub,map_one,map_mul,starRingEnd_self_apply,mul_sub,mul_one,mul_left_comm,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,unit,one_pow,Complex.ofReal_one,mul_one]
  rw [mob,e,div_eq_iff p]
  change z * conj w = z * direction (-2*w.arg) * w
  have conj_eq : conj w = (‖w‖:ℂ)*direction (-w.arg) := by
    have q := congrArg (conj : ℂ → ℂ) (polar w)
    rw [map_mul,Complex.conj_ofReal,formula,← Complex.exp_conj] at q
    rw [← q,formula]
    simp
  rw [mul_assoc,conj_eq]
  have r : direction (-2*w.arg) * w = (‖w‖:ℂ)*direction (-w.arg) := by
    calc
      _ = direction (-2*w.arg) * ((‖w‖:ℂ)*direction w.arg) := congrArg _ (polar w).symm
      _ = _ := by rw [mul_left_comm,← dir_add,show -2*w.arg+w.arg = -w.arg by ring]
  rw [r]

theorem mob_unit (small : ‖a‖ < 1) (unit : ‖z‖ = 1) : ‖mob a z‖ = 1 := by
  rw [circle small unit,norm_mul,unit,Boundary.unit,mul_one]

#print axioms mob_back

end Recenter

end
end KiwiLean.R404.Triangular.Drive

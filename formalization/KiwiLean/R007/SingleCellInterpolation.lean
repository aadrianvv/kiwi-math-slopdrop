import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Group.Indicator
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/-! An integer-mesh replacement loses **only one white cell**. Multiply the
Gaussian readout by its deterministic square-root normalization. Its kernel
is min(1,u/y). For k≤u≤k+1 linear interpolation of the integer observations
is then EXACT off (k,k+1). The residual on this cell is a nonnegative tent,
not an error depending on a whole stationary field. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set Real

def kernelCut (u y:ℝ):ℝ:=min 1 (u/y)
def cellDefect (k u y:ℝ):ℝ:=
  kernelCut u y-((k+1-u)*kernelCut k y+(u-k)*kernelCut (k+1) y)

theorem cell_defect_left {k u y:ℝ}(py:0<y)(hk:k≤u)(left:y≤k):cellDefect k u y=0:=by
  simp only [cellDefect,kernelCut,min_eq_left ((one_le_div py).2 (left.trans hk)),
    min_eq_left ((one_le_div py).2 left),min_eq_left ((one_le_div py).2 (by linarith : y≤k+1))]
  ring

theorem cell_defect_right {k u y:ℝ}(py:0<y)(hk:u≤k+1)(right:k+1≤y):cellDefect k u y=0:=by
  simp only [cellDefect,kernelCut,min_eq_right ((div_le_one py).2 (hk.trans right)),
    min_eq_right ((div_le_one py).2 (by linarith : k≤y)),min_eq_right ((div_le_one py).2 right)]
  ring

theorem cell_defect_rises {k u y:ℝ}(py:0<y)(ky:k≤y)(yu:y≤u)(ue:u≤k+1):
    cellDefect k u y=(k+1-u)*(1-k/y):=by
  simp only [cellDefect,kernelCut,min_eq_left ((one_le_div py).2 yu),
    min_eq_right ((div_le_one py).2 ky),min_eq_left ((one_le_div py).2 (yu.trans ue))]
  ring

theorem cell_defect_falls {k u y:ℝ}(py:0<y)(ku:k≤u)(uy:u≤y)(ye:y≤k+1):
    cellDefect k u y=(u-k)*((k+1)/y-1):=by
  simp only [cellDefect,kernelCut,min_eq_right ((div_le_one py).2 uy),
    min_eq_right ((div_le_one py).2 (ku.trans uy)),min_eq_left ((one_le_div py).2 ye)]
  ring

theorem cell_defect_compact {k u y:ℝ}(pk:0<k)(pu:u∈Icc k (k+1))(py:0<y):
    0≤cellDefect k u y ∧ cellDefect k u y≤(Ioc k (k+1)).indicator (fun _=>1/k) y:=by
  by_cases iy:y∈Ioc k (k+1)
  · rw [indicator_of_mem iy]
    have yd:1/y≤1/k:=one_div_le_one_div_of_le pk iy.1.le
    rcases le_total y u with yu|uy
    · rw [cell_defect_rises py iy.1.le yu pu.2]
      have z:0≤1-k/y:=sub_nonneg.mpr ((div_le_one py).2 iy.1.le)
      have e:1-k/y≤1/y:=(by apply sub_le_iff_le_add.mpr;rw [←add_div];exact (one_le_div py).2 (by linarith [iy.2]))
      exact ⟨mul_nonneg (by linarith [pu.2]) z, (mul_le_of_le_one_left z (by linarith [pu.1])).trans (e.trans yd)⟩
    · rw [cell_defect_falls py pu.1 uy iy.2]
      have z:0≤(k+1)/y-1:=sub_nonneg.mpr ((one_le_div py).2 iy.2)
      have e:(k+1)/y-1≤1/y:=by
        apply sub_le_iff_le_add.mpr
        calc (k+1)/y≤(y+1)/y:=div_le_div_of_nonneg_right (by linarith [iy.1]) py.le
             _ = 1/y+1:=by field_simp [py.ne'];ring
      exact ⟨mul_nonneg (sub_nonneg.mpr pu.1) z, (mul_le_of_le_one_left z (by linarith [pu.2])).trans (e.trans yd)⟩
  · rw [indicator_of_notMem iy]
    have eq:cellDefect k u y=0:=by
      rcases le_total y k with L|L
      · exact cell_defect_left py pu.1 L
      by_cases endp:y≤k+1
      · exact cell_defect_left py pu.1 (le_of_not_gt fun klt=>iy ⟨klt,endp⟩)
      · exact cell_defect_right py pu.2 (le_of_not_ge endp)
    rw [eq];exact ⟨le_rfl,le_rfl⟩
#print axioms cell_defect_compact
end KiwiLean.R007.BlockApprox

import KiwiLean.R398.ArmDomain
import KiwiLean.R404.TriangularArmCoreBounds
/-! The equilateral-to-axial change of coordinates, including the exact closed core. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory TopologicalSpace KiwiLean.R398.Arm
open scoped ENNReal Topology Classical BigOperators

def areaAxialChart : ℂ ≃ₜ ℝ × ℝ where
  toFun z := (z.re-z.im/Real.sqrt 3, 2*z.im/Real.sqrt 3)
  invFun u := ⟨u.1+u.2/2,Real.sqrt 3*u.2/2⟩
  left_inv z := by
    apply Complex.ext <;> dsimp <;> field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<3)] <;> ring
  right_inv u := by
    apply Prod.ext <;> dsimp <;> field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<3)] <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by
    exact Complex.equivRealProdCLM.symm.continuous.comp ((continuous_fst.add (continuous_snd.div_const 2)).prodMk
       ((continuous_snd.const_mul (Real.sqrt 3)).div_const 2))

def areaPoint (R:ℝ) (x:Site):ℝ×ℝ:=areaAxialChart (R⁻¹ • center x)

theorem areaPoint_coordinates (R:ℝ) (x:Site):
    areaPoint R x=((x.1:ℝ)/R,(x.2:ℝ)/R):=by
  apply Prod.ext
  · change (R⁻¹ • center x).re-(R⁻¹ • center x).im/Real.sqrt 3=_
    simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul]
    change R⁻¹*((x.1:ℝ)+(x.2:ℝ)/2)-(R⁻¹*(Real.sqrt 3*(x.2:ℝ)/2))/Real.sqrt 3=_
    rw [div_eq_mul_inv (x.1:ℝ) R]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<3)]
    <;> ring
  · change 2*(R⁻¹ • center x).im/Real.sqrt 3=_
    simp only [Complex.smul_im,smul_eq_mul]
    change 2*(R⁻¹*(Real.sqrt 3*(x.2:ℝ)/2))/Real.sqrt 3=_
    rw [div_eq_mul_inv (x.2:ℝ) R]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<3)]
    <;> ring

theorem areaPoint_dist {R:ℝ} (rp:0<R) (x y:Site):
    dist (areaPoint R x) (areaPoint R y) = (latticeDist x y:ℝ)/R:=by
  simp only [areaPoint_coordinates,Prod.dist_eq,Real.dist_eq,←sub_div,abs_div,abs_of_pos rp,
    latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub,Nat.cast_max,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
  rw [abs_sub_comm (x.1:ℝ),abs_sub_comm (x.2:ℝ),max_div_div_right rp.le]

theorem areaPoint_cell {R:ℝ} (rp:0<R) (x z:Site) (t:ℕ):
    z∈reservoirCore x t ↔ dist (areaPoint R x) (areaPoint R z)≤((t/20:ℕ):ℝ)/R:=by
  rw [mem_reservoirCore,areaPoint_dist rp,div_le_div_iff_of_pos_right rp]
  exact_mod_cast Iff.rfl

#print axioms areaPoint_coordinates
#print axioms areaPoint_cell
end KiwiLean.R404.Triangular.RecordCross
end

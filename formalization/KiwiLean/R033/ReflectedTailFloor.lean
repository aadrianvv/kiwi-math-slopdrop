import KiwiLean.R033.UnitRightHeight
/-! An actual positive Gaussian floor *on all frequencies at once* for
the exponentially weak opposite-end Kac load. Unlike requiring a fixed
sign up to arbitrarily high frequency, this has a uniform positive price. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology
theorem unit_reflected_factor (F:FBM (1/2)){a:ℝ}(ab:a<1)(J w:ℝ)(z:F.Ω):
    unitRightRead F ab.le J (true,w) z=exp (-w*(J-1))*unitRightRead F ab.le 1 (true,w) z:=by
  let c:=exp (-w*(J-1))
  have fac(y:ℝ):rightWeight true w 1 J y=c*rightWeight true w 1 1 y:=by
    simp only [rightWeight,rightSlope,rightOffset,ite_true,div_one,mul_one,c,←exp_add]
    congr 1;ring
  have E(J:ℝ):unitRightRead F ab.le J (true,w) z=
      endpointIntegral a 1 (rightWeight true w 1 J) (fun y=>rightSlope true w 1*rightWeight true w 1 J y) (fun y=>F.B (y-a) z):=
    smoothBrown_physical F ab _ z
  rw [E J,E 1]
  change endpointIntegral _ _ _ _ _=c*_
  simp only [endpointIntegral,fac]
  rw [show (fun y=>rightSlope true w 1*(c*rightWeight true w 1 1 y)*F.B (y-a) z)=
    fun y=>c*(rightSlope true w 1*rightWeight true w 1 1 y*F.B (y-a) z) by funext y;ring,
    intervalIntegral.integral_const_mul]
  ring

def reflectedCoat (D w:ℝ):ℝ:=D*(1+w)*exp (-w)
theorem unit_reflected_tail_floor (F:FBM (1/2)):
    ∃D p:ℝ,0≤D ∧ 0<p ∧ ∀{a J:ℝ},∀(_a0:0≤a)(ab:a<1),2≤J→
       p≤F.μ.real {z|∀w:ℝ,0≤w→unitRightRead F ab.le J (true,w) z≤reflectedCoat D w}:=by
  obtain ⟨D,p,d0,hp,eq⟩:=uniform_fresh_height F
  refine ⟨D,p,d0,hp,?_⟩
  intro a J a0 ab j2
  rw [←eq (sub_pos.mpr ab)]
  apply measureReal_mono (h₂:=measure_ne_top F.μ _)
  intro z hz w w0
  have H:=unit_read_height F a0 ab (le_rfl:1≤(1:ℝ)) true w0 z
  have G:exp (-w*(J-1))≤exp (-w):=exp_le_exp.mpr (by nlinarith only [mul_nonneg w0 (sub_nonneg.mpr j2)])
  have B:unitRightRead F ab.le 1 (true,w) z≤(1+w)*D:=
    (le_abs_self _).trans (H.trans (mul_le_mul_of_nonneg_left hz (by linarith only [w0])))
  rw [unit_reflected_factor F ab]
  exact ((mul_le_mul_of_nonneg_left B (exp_pos _).le).trans (mul_le_mul_of_nonneg_right G
    (mul_nonneg (by linarith only [w0]) d0))).trans_eq (by unfold reflectedCoat;ring)
#print axioms unit_reflected_factor
#print axioms unit_reflected_tail_floor
end KiwiLean.R033

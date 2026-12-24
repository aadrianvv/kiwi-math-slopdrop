import KiwiLean.S0002.NegativeRDirection
import KiwiLean.S0002.EuclideanOrbit
import KiwiLean.S0002.TrialGeometry
import KiwiLean.S0002.StereographicFrame
import Mathlib.Data.Fin.VecNotation

/-! Concrete orthonormal equator for the quartic negative direction. -/
namespace KiwiLean.S0002.PhysicalFourier.NegativeTrial
noncomputable section
open Real _root_.KiwiLean.S0002.StereographicFrame _root_.KiwiLean.S0002.Perturbation _root_.KiwiLean.S0002.NegativeRDirection
open scoped InnerProductSpace

def e : E := xyz.symm ![ea,-ea,0]
def g : E := xyz.symm ![eb,eb,-2*eb]
def n : E := xyz.symm normal

def q (x : E) : ℝ := quartic (xyz x)

theorem q_smooth (k : WithTop ℕ∞) : ContDiff ℝ k q := by unfold q quartic rIn; fun_prop

theorem q_deriv (x v : E) : fderiv ℝ q x v=fderiv ℝ quartic (xyz x) (xyz v) := by
  have H : Differentiable ℝ quartic := by unfold quartic rIn; fun_prop
  exact congrArg (fun L : E→L[ℝ] ℝ ↦ L v) (((H _).hasFDerivAt.comp x xyz.hasFDerivAt).fderiv)

private theorem inner_xyz (x y : E) : ⟪x,y⟫_ℝ=StereographicFrame.dot (xyz x) (xyz y) := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,StereographicFrame.dot,xyz]; ring
private theorem squares' : ea^2=1/2 ∧ eb^2=1/6 ∧ en^2=1/3 := by norm_num [ea,eb,en,div_pow,Real.sq_sqrt]

theorem xyz_e : xyz e= ![ea,-ea,0] := xyz.apply_symm_apply _
theorem xyz_g : xyz g= ![eb,eb,-2*eb] := xyz.apply_symm_apply _
theorem xyz_n : xyz n=normal := xyz.apply_symm_apply _

theorem eu : ‖e‖=1 := by
  have H := inner_xyz e e
  rw [real_inner_self_eq_norm_sq,xyz_e] at H
  simp [StereographicFrame.dot] at H
  nlinarith only [H,squares'.1,norm_nonneg e]
theorem gu : ‖g‖=1 := by
  have H := inner_xyz g g
  rw [real_inner_self_eq_norm_sq,xyz_g] at H
  simp [StereographicFrame.dot] at H
  nlinarith only [H,squares'.2.1,norm_nonneg g]
theorem nu : ‖n‖=1 := by
  have H := inner_xyz n n
  rw [real_inner_self_eq_norm_sq,xyz_n] at H
  simp [StereographicFrame.dot,normal] at H
  nlinarith only [H,squares'.2.2,norm_nonneg n]
theorem eg : ⟪e,g⟫_ℝ=0 := by rw [inner_xyz,xyz_e,xyz_g]; simp [StereographicFrame.dot]
theorem en0 : ⟪e,n⟫_ℝ=0 := by rw [inner_xyz,xyz_e,xyz_n]; simp [StereographicFrame.dot,normal]
theorem gn : ⟪g,n⟫_ℝ=0 := by rw [inner_xyz,xyz_g,xyz_n]; simp [StereographicFrame.dot,normal]; ring

def b (t : ℝ) := orbitPoint e g t
def v (t : ℝ) := orbitVelocity e g t

theorem b_xyz (t : ℝ) : xyz (b t)=base t := by
  unfold b orbitPoint
  rw [map_add,map_smul,map_smul,xyz_e,xyz_g]
  funext i; fin_cases i <;> simp [base] <;> ring

theorem b_unit (t : ℝ) : ‖b t‖=1 := (orbit_unit e g eu gu eg t).1
theorem v_unit (t : ℝ) : ‖v t‖=1 := (orbit_unit e g eu gu eg t).2
theorem b_v (t : ℝ) : ⟪b t,v t⟫_ℝ=0 := by
  have ge : ⟪g,e⟫_ℝ=0 := (real_inner_comm ..).trans eg
  simp [b,v,orbitPoint,orbitVelocity,inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,
     eu,gu,eg,ge];ring
theorem b_n (t : ℝ) : ⟪b t,n⟫_ℝ=0 := by simp [b,orbitPoint,inner_add_left,real_inner_smul_left,en0,gn]
theorem v_n (t : ℝ) : ⟪v t,n⟫_ℝ=0 := by simp [v,orbitVelocity,inner_add_left,real_inner_smul_left,en0,gn]

theorem on_b (t : ℝ) : q (b t)=1/4 := by rw [q,b_xyz]; exact actual_quartic t
theorem on_v (t : ℝ) : q (v t)=1/4 := by rw [←show b (t+π/2)=v t by simp [b,v]];exact on_b _
theorem dn_b (t : ℝ) : fderiv ℝ q (b t) n=Real.sqrt 2*Real.sin (3*t) := by
  rw [q_deriv,b_xyz,xyz_n];exact actual_normal_third_mode t
theorem dn_v (t : ℝ) : fderiv ℝ q (v t) n=Real.sqrt 2*Real.sin (3*(t+π/2)) := by
  rw [←show b (t+π/2)=v t by simp [b,v]];exact dn_b _
theorem tangent_derivative_zero (t : ℝ) : fderiv ℝ q (b t) (v t)=0 := by
  have D := (((q_smooth 1).differentiable (by decide)) _).hasFDerivAt.comp_hasDerivAt t (deriv_point e g t)
  change HasDerivAt (q ∘ b) _ t at D
  have C : q ∘ b=fun _ => (1/4:ℝ) := funext on_b
  rw [C] at D
  exact D.unique (hasDerivAt_const _ _)

#print axioms dn_b
#print axioms tangent_derivative_zero
end
end KiwiLean.S0002.PhysicalFourier.NegativeTrial

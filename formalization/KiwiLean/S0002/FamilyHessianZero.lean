import KiwiLean.S0002.FamilyHessianBase
/-! Compactness in all three parameters yields the same ε for every normal
basepoint, tangent direction, and interpolation shape. -/
namespace KiwiLean.S0002.FamilyHessian
open KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Set Filter Metric NormedSpace
open scoped Topology InnerProductSpace ContDiff
variable (G : ℝ×E→ℝ) (hG : ContDiff ℝ 2 G)
include hG in
theorem zero_hessian (s : ℝ) (u v : E) (hu : u≠0) : hess G (0,s,u,v)=‖v‖^2 := by
  rw [hess_actual G hG _ _ _ _ hu]
  have F : (fun t : ℝ ↦ energyAt G 0 s (linePoint u v t))=fun t : ℝ ↦
      ‖u‖^2/2+t*⟪u,v⟫_ℝ+(t^2/2)*‖v‖^2 := by
    funext t
    simp [energyAt,linePoint,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  rw [F]
  have D : deriv (fun t : ℝ ↦ ‖u‖^2/2+t*⟪u,v⟫_ℝ+(t^2/2)*‖v‖^2)=
      (fun t : ℝ ↦ ⟪u,v⟫_ℝ+t*‖v‖^2) := by
    funext t
    have H := (((hasDerivAt_id t).mul_const (⟪u,v⟫_ℝ)).const_add (‖u‖^2/2)).add
      ((((hasDerivAt_id t).pow 2).div_const 2).mul_const (‖v‖^2))
    exact H.deriv.trans (by dsimp;ring)
  rw [D]
  exact ((hasDerivAt_id (0:ℝ)).mul_const (‖v‖^2) |>.const_add (⟪u,v⟫_ℝ)).deriv.trans (one_mul _)


#print axioms zero_hessian
end
end KiwiLean.S0002.FamilyHessian

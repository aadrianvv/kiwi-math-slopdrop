import KiwiLean.R404.Dec23GPSPhysicalQuadEncoding

/-! Exact axial chart of the Euclidean triangular mesh. In particular
Cartesian L∞ (the CCK cluster cutoff metric) and the two axial test
coordinates are not silently identified. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Real

def nativeAxes : Plane ≃ₜ (ℝ×ℝ) where
  toFun z := (z 0-z 1/sqrt 3, 2*z 1/sqrt 3)
  invFun x := WithLp.toLp 2 ![x.1+x.2/2,sqrt 3*x.2/2]
  left_inv z := by
    have nz:sqrt 3≠0:=Real.sqrt_ne_zero'.mpr (by norm_num)
    ext i
    fin_cases i
    · change z 0-z 1/sqrt 3+(2*z 1/sqrt 3)/2=z 0
      ring
    · change sqrt 3*(2*z 1/sqrt 3)/2=z 1
      field_simp
  right_inv x := by
    have nz:sqrt 3≠0:=Real.sqrt_ne_zero'.mpr (by norm_num)
    apply Prod.ext
    · change x.1+x.2/2-(sqrt 3*x.2/2)/sqrt 3=x.1
      field_simp
      ring
    · change 2*(sqrt 3*x.2/2)/sqrt 3=x.2
      field_simp
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (fun _:Fin 2=>ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop

theorem axes_scaled (R:ℝ)(z:Site) :
    nativeAxes (scaled R z)=((z.1:ℝ)/R,(z.2:ℝ)/R) := by
  have nz:sqrt 3≠0:=Real.sqrt_ne_zero'.mpr (by norm_num)
  apply Prod.ext
  · change R⁻¹*((z.1:ℝ)+z.2/2)-(R⁻¹*(sqrt 3*z.2/2))/sqrt 3=(z.1:ℝ)/R
    rw [div_eq_mul_inv (z.1:ℝ) R]
    field_simp [nz]
    ring
  · change (2*(R⁻¹*(sqrt 3*z.2/2)))/sqrt 3=(z.2:ℝ)/R
    rw [div_eq_mul_inv (z.2:ℝ) R]
    field_simp [nz]
  

#print axioms nativeAxes
#print axioms axes_scaled
end KiwiLean.R404.Triangular.GPSPlane
end



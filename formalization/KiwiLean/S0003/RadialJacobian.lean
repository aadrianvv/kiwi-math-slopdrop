import KiwiLean.S0003.RadialFirstVariation

/-! Exact derivative of the radial metric coefficient under the
deformation r ↦ r + δ χ(r) f(θ). The derivative of the tangential
correction and uniform second-order estimates remain separate. -/
namespace KiwiLean.S0003
noncomputable section

def radialCoefficient (k : ℕ) (r c cp f δ : ℝ) :=
  (r+δ*c*f)^k / (1+δ*cp*f)

theorem radialCoefficient_deriv (k : ℕ) (r c cp f : ℝ) :
    HasDerivAt (radialCoefficient k r c cp f)
      ((k:ℝ)*r^(k-1)*c*f-r^k*cp*f) 0 := by
  have hn : HasDerivAt (fun δ : ℝ => r+δ*c*f) (c*f) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const c).mul_const f).const_add r
  have hd : HasDerivAt (fun δ : ℝ => 1+δ*cp*f) (cp*f) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const cp).mul_const f).const_add 1
  have hh := (hn.pow k).div hd (by simp)
  have he : (↑k * (r + 0*c*f) ^ (k-1) * (c*f) * (1+0*cp*f)
      - (r+0*c*f)^k*(cp*f))/(1+0*cp*f)^2 =
      (k:ℝ)*r^(k-1)*c*f-r^k*cp*f := by ring
  rw [←he]
  exact hh

theorem weighted_radialCoefficient_deriv (k : ℕ) (r c cp f β : ℝ)
    (hr : 0 < r) :
    HasDerivAt (fun δ => (β^2/(2*r^(2*k)))*radialCoefficient k r c cp f δ)
      (β^2/2*f*((k:ℝ)*c/r^(k+1)-cp/r^k)) 0 := by
  have hh := (radialCoefficient_deriv k r c cp f).const_mul (β^2/(2*r^(2*k)))
  convert hh using 1
  cases k with
  | zero => simp; ring
  | succ k =>
    push_cast
    field_simp [hr.ne']
    ring

#print axioms radialCoefficient_deriv
#print axioms weighted_radialCoefficient_deriv
end
end KiwiLean.S0003

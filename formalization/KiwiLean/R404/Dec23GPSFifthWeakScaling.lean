import KiwiLean.R404.Dec23GPSContinuousScales

/-! Scale gain for a marked fifth arm. Charging ordinary five arms at *all*
mesh sites would lose powers of the mesh. Requiring the queried site also
to have actually fired and to have had its own four initial arms gives the
strict positive exponent 3/4, uniformly along the real mesh. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace KiwiLean.R404.GPSScale

theorem marked_fifth_mixed_scaling {R e c N q x y A B D K:ℝ} (rp:0<R) (ep:0<e) (cp:0<c)
    (nn:0≤N) (qn:0≤q) (xn:0≤x) (yn:0≤y) (_kn:0≤K)
    (sites:N≤A*R^2) (marks:q*R^(3/4:ℝ)≤B) (four:x*(e*R)^(5/4:ℝ)≤D)
    (five:y≤K*(e/c)^(3/2:ℝ)):
    N*(q*x*y)≤(A*B*D*K/c^(3/2:ℝ))*e^(1/4:ℝ) :=by
  have Ra:0<R^(3/4:ℝ):=Real.rpow_pos_of_pos rp _
  have Rb:0<R^(5/4:ℝ):=Real.rpow_pos_of_pos rp _
  have eb:0<e^(5/4:ℝ):=Real.rpow_pos_of_pos ep _
  have v:0<(e*R)^(5/4:ℝ):=Real.rpow_pos_of_pos (mul_pos ep rp) _
  have Rsplit : R^(3/4:ℝ)*R^(5/4:ℝ)=R^2:=by
    rw [←Real.rpow_add rp];norm_num
  have esplit : e^(5/4:ℝ)*e^(1/4:ℝ)=e^(3/2:ℝ):=by
    rw [←Real.rpow_add ep];norm_num
  have w:=mul_le_mul ((le_div_iff₀ Ra).mpr marks) ((le_div_iff₀ v).mpr four) xn
      (qn.trans ((le_div_iff₀ Ra).mpr marks))
  calc
    N*(q*x*y)≤(A*R^2)*((B/R^(3/4:ℝ))*(D/(e*R)^(5/4:ℝ))*(K*(e/c)^(3/2:ℝ))):=
      mul_le_mul sites (mul_le_mul w five yn ((mul_nonneg qn xn).trans w))
        (mul_nonneg (mul_nonneg qn xn) yn) (nn.trans sites)
    _=(A*B*D*K/c^(3/2:ℝ))*e^(1/4:ℝ):=by
      rw [Real.mul_rpow ep.le rp.le,Real.div_rpow ep.le cp.le,←Rsplit,←esplit]
      field_simp [Ra.ne',Rb.ne',eb.ne',(Real.rpow_pos_of_pos cp (3/2:ℝ)).ne']


#print axioms marked_fifth_mixed_scaling
end KiwiLean.R404.GPSScale

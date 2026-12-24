import KiwiLean.R404.Dec23GPSContinuousScales

/-! Scale gain for a marked fifth arm. Charging ordinary five arms at *all*
mesh sites would lose powers of the mesh. Requiring the queried site also
to have actually fired and to have had its own four initial arms gives the
strict positive exponent 3/4, uniformly along the real mesh. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace KiwiLean.R404.GPSScale

theorem marked_fifth_scaling {R e c N q x y A B D K:ℝ} (rp:0<R) (ep:0<e) (cp:0<c)
    (nn:0≤N) (qn:0≤q) (xn:0≤x) (yn:0≤y) (_kn:0≤K)
    (sites:N≤A*R^2) (marks:q*R^(3/4:ℝ)≤B) (four:x*(e*R)^(5/4:ℝ)≤D)
    (five:y≤K*(e/c)^2):
    N*(q*x*y)≤(A*B*D*K/c^2)*e^(3/4:ℝ) :=by
  have Ra:0<R^(3/4:ℝ):=Real.rpow_pos_of_pos rp _
  have Rb:0<R^(5/4:ℝ):=Real.rpow_pos_of_pos rp _
  have eb:0<e^(5/4:ℝ):=Real.rpow_pos_of_pos ep _
  have v:0<(e*R)^(5/4:ℝ):=Real.rpow_pos_of_pos (mul_pos ep rp) _
  have Rsplit : R^(3/4:ℝ)*R^(5/4:ℝ)=R^2:=by
    rw [←Real.rpow_add rp];norm_num
  have esplit : e^(5/4:ℝ)*e^(3/4:ℝ)=e^2:=by
    rw [←Real.rpow_add ep];norm_num
  have w:=mul_le_mul ((le_div_iff₀ Ra).mpr marks) ((le_div_iff₀ v).mpr four) xn
      (qn.trans ((le_div_iff₀ Ra).mpr marks))
  calc
    N*(q*x*y)≤(A*R^2)*((B/R^(3/4:ℝ))*(D/(e*R)^(5/4:ℝ))*(K*(e/c)^2)):=
      mul_le_mul sites (mul_le_mul w five yn ((mul_nonneg qn xn).trans w))
        (mul_nonneg (mul_nonneg qn xn) yn) (nn.trans sites)
    _=(A*B*D*K/c^2)*e^(3/4:ℝ):=by
      rw [Real.mul_rpow ep.le rp.le,div_pow,←Rsplit,←esplit]
      field_simp [Ra.ne',Rb.ne',eb.ne',cp.ne']
      <;> ring

/-- Literal inner and outer integer radii, with the extra layer used in
the five-arm word construction. No asymptotic replacement of a floor
by its argument or premise at all coarse meshes is needed. -/
theorem fifth_floor_geometry {e c R:ℝ} (ep:0<e) (cp:0<c) (rp:0<R) (small:8*e≤c)
    (mesh:2≤e*R):
    let r:=⌊e*R⌋₊; let t:=⌊c*R⌋₊
    1≤r ∧ (r+1)+1<t ∧ e*R≤2*(r:ℝ) ∧ ((r:ℝ)+1)/(t:ℝ)≤4*(e/c) :=by
  let r:=⌊e*R⌋₊; let t:=⌊c*R⌋₊
  have re:(r:ℝ)≤e*R:=Nat.floor_le (mul_nonneg ep.le rp.le)
  have er:e*R<(r:ℝ)+1:=Nat.lt_floor_add_one _
  have ct:c*R<(t:ℝ)+1:=Nat.lt_floor_add_one _
  have size:8*(e*R)≤c*R:=by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right small rp.le
  have low:1≤r:=Nat.le_floor (by norm_num;linarith only [mesh])
  have sep:(r:ℝ)+3≤(t:ℝ):=by linarith only [size,mesh,re,ct]
  have sepN:r+3≤t:=by exact_mod_cast sep
  have sep':(r+1)+1<t:=by omega
  have tp:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  have bound:(r:ℝ)+1≤2*(e*R):=by linarith only [mesh,re]
  have floor:c*R≤2*(t:ℝ):=by linarith only [mesh,size,ct]
  refine ⟨low,sep',by linarith only [mesh,er],?_⟩
  apply (div_le_iff₀ tp).mpr
  rw [show 4*(e/c)*(t:ℝ)=(4*e*(t:ℝ))/c by ring]
  apply (le_div_iff₀ cp).mpr
  calc ((r:ℝ)+1)*c≤(2*(e*R))*c:=mul_le_mul_of_nonneg_right bound cp.le
       _=2*e*(c*R):=by ring
       _≤2*e*(2*(t:ℝ)):=mul_le_mul_of_nonneg_left floor (by positivity)
       _=4*e*(t:ℝ):=by ring

#print axioms marked_fifth_scaling
#print axioms fifth_floor_geometry
end KiwiLean.R404.GPSScale

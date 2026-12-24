import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section
namespace KiwiLean.R404.GPSArms
theorem mixed_large {c u d:ℝ} (c0:0<c) (u0:0<u) (d0:0<d) (ud:u≤d) (cd:c≤d)
    (i j n:ℕ) (hn:3≤n) {q x y z:ℝ} (q0:0≤q) (x0:0≤x) (y0:0≤y) (z0:0≤z):
    q*(u^i/u^(n-3)*y)*(1/d^(n-3)*x)*(c^(n+2)/c^j*z)≤
      q*(u^i/c^j)*d^8*(c/(u*d))^n*x*y*z:=by
  have up:u^(n-3)*u^3=u^n:=by rw [←pow_add,Nat.sub_add_cancel hn]
  have dp:d^(n-3)*d^3=d^n:=by rw [←pow_add,Nat.sub_add_cancel hn]
  have constant:u^3*d^3*c^2≤d^8:=by
    calc _ ≤ d^3*d^3*d^2:=by gcongr
         _ = _:=by ring
  let V:=q*(u^i/c^j)*(c/(u*d))^n*x*y*z
  have V0:0≤V:=by dsimp only [V];positivity
  calc _ = (u^3*d^3*c^2)*V:=by dsimp only [V];rw [pow_add,div_pow,mul_pow,←up,←dp];field_simp
       _ ≤ d^8*V:=mul_le_mul_of_nonneg_right constant V0
       _ = _:=by dsimp only [V];ring

theorem mixed_small {c u d:ℝ} (c0:0<c) (u1:1≤u) (d1:1≤d) (ud:u≤d) (cd:c≤d)
    (i j n:ℕ) (n3:n≤3) {q x y z:ℝ} (q0:0≤q) (x1:1≤x) (y1:1≤y) (z0:0≤z):
    q*(c^(n+2)/c^j*z)≤q*(u^i/c^j)*d^8*(c/(u*d))^n*x*y*z:=by
  have d0:0<d:=zero_lt_one.trans_le d1
  have u0:0<u:=zero_lt_one.trans_le u1
  have small:c^2*(u*d)^n≤d^8:=by
    calc _ ≤ d^2*(d*d)^n:=by gcongr
         _ = d^(2+2*n):=by rw [pow_add,pow_mul,pow_two]
         _ ≤ d^8:=pow_le_pow_right₀ d1 (by omega)
  have shape:c^(n+2)/c^j≤(u^i/c^j)*d^8*(c/(u*d))^n:=by
    have h:=small.trans (le_mul_of_one_le_left (pow_nonneg d0.le 8) (one_le_pow₀ u1 :1≤u^i))
    rw [pow_add,div_pow]
    calc _ = (c^n/(c^j*(u*d)^n))*(c^2*(u*d)^n):=by field_simp
         _ ≤ (c^n/(c^j*(u*d)^n))*(u^i*d^8):=mul_le_mul_of_nonneg_left h (by positivity)
         _ = _:=by ring
  have first:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right shape z0) q0
  have H:=one_le_mul_of_one_le_of_one_le x1 y1
  have buff:=mul_le_mul_of_nonneg_left H (mul_nonneg (mul_nonneg q0 (by positivity : 0≤(u^i/c^j)*d^8*(c/(u*d))^n)) z0)
  linarith only [first,buff]

#print axioms mixed_large
#print axioms mixed_small
end KiwiLean.R404.GPSArms

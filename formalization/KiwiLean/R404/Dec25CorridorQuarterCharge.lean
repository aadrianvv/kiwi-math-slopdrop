import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! Unscaled gate cost: one boundary row costs O(J^{-1/4}), not order one. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open scoped Classical
theorem quarter_charge {n r h:ℕ}{K H:ℝ}
    (rk:1≤r)(hk:2*r+2≤h)(Kp:0≤K)
    (coarse:(n:ℝ)*r≤H*h):
    24*(n:ℝ)*(K*(((2*r+2:ℕ):ℝ)/h)^(5/4:ℝ))
    ≤24*K*4^(5/4:ℝ)*H*((r:ℝ)/h)^(1/4:ℝ):=by
  have rp:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hp:0<(h:ℝ):=by exact_mod_cast (show 0<h by omega)
  let a:ℝ:=(r:ℝ)/h
  have ap:0<a:=div_pos rp hp
  have rat:(((2*r+2:ℕ):ℝ)/h) ≤4*a:=by
    unfold a
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show 2*r+2≤4*r by omega)) hp.le
  have norm: (n:ℝ)*a≤H:=by
    unfold a;rw [←mul_div_assoc];exact (div_le_iff₀ hp).mpr coarse
  have sq:a^(5/4:ℝ)=a*a^(1/4:ℝ):=by
    calc _=a^(1+(1/4:ℝ)):=by norm_num
         _=a*a^(1/4:ℝ):=by rw [Real.rpow_add ap,Real.rpow_one]
  calc 24*(n:ℝ)*(K*(((2*r+2:ℕ):ℝ)/h)^(5/4:ℝ))≤
        24*(n:ℝ)*(K*(4*a)^(5/4:ℝ)):=by gcongr
       _=(24*K*4^(5/4:ℝ)*a^(1/4:ℝ))*((n:ℝ)*a):=by rw [Real.mul_rpow (by norm_num) ap.le,sq];ring
       _ ≤ (24*K*4^(5/4:ℝ)*a^(1/4:ℝ))*H:=mul_le_mul_of_nonneg_left norm (by positivity)
       _ = _:=by dsimp only [a];ring


#print axioms quarter_charge
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
end

import KiwiLean.R404.Dec23BoundaryGapPrice
import KiwiLean.R404.Dec23GatedDefectPrice
/-! Remove the one edge exception without any site-location factor. A
physical three-arm power \(a/t)^e\) loses any arbitrarily small exponent
in the one missing annulus, and no geometric restriction at the outer
boundary. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal MeasureTheory Real
open scoped Classical ENNReal BigOperators

theorem dyadic_three_reprice {p:Icc (0:ℝ) 1}{x:Site}{L:ℕ}{K e:ℝ}
    (e0:0≤e)(K0:0≤K)
    (power:∀s t:ℕ,2≤s→s≤t→t≤L→(siteLaw p).real (edgeThree x s t)≤K*((s:ℝ)/t)^e)
    (s t m:ℕ)(s2:2≤s)(st:s≤t)(tL:t≤L)(ratio:s*2^m≤2*t):
    (siteLaw p).real (edgeThree x s t)≤(K*2^e)*((2^e)⁻¹)^m:=by
  have t0:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  have size:(s:ℝ)/t≤2/(2:ℝ)^m:=by apply (div_le_div_iff₀ t0 (by positivity)).mpr;exact_mod_cast ratio
  have powers:((2:ℝ)^m)^e=((2:ℝ)^e)^m:=by
    rw [←Real.rpow_natCast 2 m,←Real.rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm,Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
  apply (power s t s2 st tL).trans
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) size e0) K0).trans_eq
  rw [Real.div_rpow (by norm_num:(0:ℝ)≤2) (by positivity),powers,div_eq_mul_inv,inv_pow]
  ring

theorem edge_cap_from_three_power {p:Icc (0:ℝ) 1}{x:Site}{a J L:ℕ}{K e q:ℝ}
    (a3:3≤a)(top:a*2^J≤L)(e0:0≤e)(K1:1≤K)(gap:((2:ℝ)^e)⁻¹<q)
    (power:∀s t:ℕ,2≤s→s≤t→t≤L→(siteLaw p).real (edgeThree x s t)≤K*((s:ℝ)/t)^e):
    let A:=K*2^e
    (siteLaw p).real (edgeCap x a J)≤(A+A^2/(1-((2:ℝ)^e)⁻¹/q))*q^J:=by
  let A:=K*2^e
  let z:=((2:ℝ)^e)⁻¹
  have kp:0≤K:=zero_le_one.trans K1
  have one:1≤A:=one_le_mul_of_one_le_of_one_le K1 (Real.one_le_rpow (by norm_num:(1:ℝ)≤2) e0)
  have an:0≤A:=zero_le_one.trans one
  have z0:0≤z:=by dsimp only [z];positivity
  have basic:=dyadic_three_reprice e0 kp power
  have grow(i j:ℕ)(h:i≤j):a*2^i≤a*2^j:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide:(0:ℕ)<2) h)
  have aTop:a≤a*2^J:=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have base:(siteLaw p).real (edgeThree x a (a*2^J))≤A*z^J:=basic _ _ _ (by omega) aTop top (by omega)
  have lo(j:ℕ)(hj:j≤J):(siteLaw p).real (loEdge x a j)≤A*z^j:=by
    by_cases zero:j=0
    · subst j;simpa only [loEdge,ite_eq_left rfl,probReal_univ,pow_zero,mul_one] using one
    rw [loEdge,ite_eq_right zero]
    have big:=grow 1 j (by omega);norm_num at big
    exact basic _ _ _ (by omega) (by omega) ((Nat.sub_le _ _).trans ((grow j J hj).trans top)) (by omega)
  have hi(j:ℕ)(hj:j≤J):(siteLaw p).real (hiEdge x a j J)≤A*z^(J-j):=by
    by_cases same:j=J
    · subst j;simpa only [hiEdge,ite_eq_left rfl,probReal_univ,Nat.sub_self,pow_zero,mul_one] using one
    rw [hiEdge,ite_eq_right same]
    have low:a≤a*2^(j+1):=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    apply basic _ _ _ (by omega) (grow (j+1) J (by omega)) top
    rw [Nat.mul_assoc,←pow_add,show j+1+(J-j)=J+1 by omega,pow_succ]
    omega
  have priced:=one_defect_edge_cost p x (by omega:0<a) J z0 an base lo hi
  change _≤(A+A^2/(1-z/q))*q^J
  apply priced.trans
  calc (A+(J+1:ℕ)*A*A)*z^J=A*z^J+A^2*((J+1:ℕ)*z^J):=by ring
       _≤A*q^J+A^2*(q^J/(1-z/q)):=add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z0 gap.le _) an)
           (mul_le_mul_of_nonneg_left (absorb_one_transition z0 gap J) (sq_nonneg _))
       _=_:=by ring

#print axioms edge_cap_from_three_power
end KiwiLean.R404.Triangular.ArmMenger
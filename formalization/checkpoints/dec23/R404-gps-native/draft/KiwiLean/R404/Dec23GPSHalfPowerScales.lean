import KiwiLean.R404.Dec23GPSContinuousScales

/-! Translating the two-exponent proof to the *actual* real physical mesh.
The remaining exponent is one half, not an arbitrarily small epsilon; the
full pivotal clock stays R^(-3/4) throughout. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace KiwiLean.R404.GPSScale

def gamma:ℝ:=2^(1/2:ℝ)

theorem mixed_choices : 2≤alpha ∧ alpha*alpha<4*2 ∧ gamma=4*2/(alpha*alpha) ∧ 1<gamma:=by
  have B:((2:ℝ)^(1:ℝ))≤2^(5/4:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have D:0<alpha:=Real.rpow_pos_of_pos (by norm_num) _
  have E:alpha*alpha=2^(5/2:ℝ):=by
    unfold alpha;rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)];norm_num
  have up:(2:ℝ)^(5/2:ℝ)<2^(3:ℝ):=Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  refine ⟨by simpa only [Real.rpow_one,alpha] using B,by rw [E];norm_num at up ⊢;exact up,?_,Real.one_lt_rpow (by norm_num) (by norm_num)⟩
  apply (eq_div_iff (mul_pos D D).ne').mpr
  rw [E];change (2:ℝ)^(1/2:ℝ)*2^(5/2:ℝ)=_
  rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)];norm_num

theorem half_power_bin {R c e:ℝ} (cp:0<c) (ep:0<e) (rp:0<R)
    (room:2≤c*R) {k:ℕ} (kp:1≤k) (ks:(k:ℝ)≤e*R) :
    let j:=Nat.log 2 ⌊c*R⌋₊;let K:=Nat.log 2 k
    R^(5/4:ℝ)/(2:ℝ)^j≤(4/c)*R^(1/4:ℝ) ∧ gamma^(K+1)≤(2*e)^(1/2:ℝ)*R^(1/2:ℝ):=by
  intro j K
  have fb: c*R/4≤(2:ℝ)^j:=by exact_mod_cast (floor_bin cp room).1
  have rp':(0:ℝ)<(2:ℝ)^j:=by positivity
  have HR:R^(5/4:ℝ)=R*R^(1/4:ℝ):=by
    conv_rhs=>lhs;rw [←Real.rpow_one R]
    rw [←Real.rpow_add rp];norm_num
  have r14:0≤R^(1/4:ℝ):=Real.rpow_nonneg rp.le _
  have kbd:((2:ℕ)^K:ℝ)≤e*R:=(show ((2:ℕ)^K:ℝ)≤(k:ℝ) by exact_mod_cast (bin k kp).1).trans ks
  have next:((2:ℕ)^(K+1):ℝ)≤(2*e)*R:=by
    rw [pow_succ];push_cast at kbd ⊢;linarith only [kbd]
  constructor
  · rw [HR,div_le_iff₀ rp']
    have A:R≤(4/c)*(2:ℝ)^j:=by
      rw [show 4/c*(2:ℝ)^j=(4*(2:ℝ)^j)/c by ring,le_div_iff₀ cp];linarith only [fb]
    linarith only [mul_le_mul_of_nonneg_right A r14]
  · rw [gamma,dyadic_rpow,←Real.mul_rpow (show 0≤2*e by positivity) rp.le]
    exact Real.rpow_le_rpow (by positivity) next (by norm_num)

theorem half_power_price {R c e q L D:ℝ} (cp:0<c) (ep:0<e) (rp:0<R) (room:2≤c*R)
    {k:ℕ} (kp:1≤k) (ks:(k:ℝ)≤e*R) (q0:0≤q) (d0:0≤D) (rate:q*R^(3/4:ℝ)≤L):
    let j:=Nat.log 2 ⌊c*R⌋₊;let K:=Nat.log 2 k
    R^(5/4:ℝ)*(D*q*(1/(2:ℝ)^j)*gamma^(K+1))≤(D*(4/c)*L)*(2*e)^(1/2:ℝ):=by
  intro j K
  obtain ⟨a,b⟩:=half_power_bin cp ep rp room kp ks
  have combine:R^(1/4:ℝ)*R^(1/2:ℝ)=R^(3/4:ℝ):=by rw [←Real.rpow_add rp];norm_num
  calc _ = D*q*(R^(5/4:ℝ)/(2:ℝ)^j)*gamma^(K+1):=by ring
       _ ≤ D*q*((4/c)*R^(1/4:ℝ))*((2*e)^(1/2:ℝ)*R^(1/2:ℝ)):=by
         apply mul_le_mul (mul_le_mul_of_nonneg_left a (mul_nonneg d0 q0)) b (pow_nonneg (zero_le_one.trans mixed_choices.2.2.2.le) _) (by positivity)
       _ = (D*(4/c)*(2*e)^(1/2:ℝ))*(q*R^(3/4:ℝ)):=by rw [←combine];ring
       _ ≤ (D*(4/c)*(2*e)^(1/2:ℝ))*L:=mul_le_mul_of_nonneg_left rate (by positivity)
       _ = _:=by ring

#print axioms mixed_choices
#print axioms half_power_price
end KiwiLean.R404.GPSScale

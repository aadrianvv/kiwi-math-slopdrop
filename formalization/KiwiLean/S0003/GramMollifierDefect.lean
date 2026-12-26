import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! Correcting a nonorthonormal data source by J(p)/J(x) costs only the
same radial drift-size error as the metric perturbation, UNIFORMLY in
the positive regularization scale ε. This estimate uses both moving
Gram inequalities; a two-sided bound by unrelated fixed constants is
not enough. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Real

theorem small_power_slope (d:ℕ) {t:ℝ} (t0:0≤t) (t1:t≤1):
    (1+t)^d-1≤((d:ℝ)*2^d)*t:=by
  induction d with
  | zero=>simp
  | succ d ih=>
    have h:0≤1+t:=by positivity
    have e:0≤(d:ℝ)*2^d*t:=by positivity
    have v:(1+t)^d*(1+t)-1≤((d:ℝ)*2^d*t)*2+t:=calc
      _ = ((1+t)^d-1)*(1+t)+t := by ring
      _ ≤ ((d:ℝ)*2^d*t)*(1+t)+t := add_le_add (mul_le_mul_of_nonneg_right ih h) le_rfl
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (by linarith) e) le_rfl
    have u:1≤(2:ℝ)^d:=one_le_pow₀ (by norm_num)
    rw [pow_succ,Nat.cast_succ,pow_succ]
    nlinarith [v,mul_le_mul_of_nonneg_right u t0]

theorem gram_ratio_error {a b t:ℝ} (d:ℕ) (bp:0<b) (t0:0≤t) (t1:t≤1)
    (ab:a≤(1+t)^d*b) (ba:b≤(1+t)^d*a):
    |a/b-1|≤((d:ℝ)*2^d)*t:=by
  let W:=(1+t)^d
  let u:=a/b
  have wp:1≤W:=one_le_pow₀ (by linarith)
  have hi:u≤W:=(div_le_iff₀ bp).mpr ab
  have lo:1≤W*u:=by rw [show W*u=W*a/b by dsimp only [u];ring,le_div_iff₀ bp,one_mul];exact ba
  have v:|u-1|≤W-1:=by
    apply abs_le.mpr
    constructor
    · by_cases h:1≤u
      · linarith
      · have P:=mul_nonneg (sub_nonneg.mpr wp) (sub_nonneg.mpr (le_of_not_ge h))
        linarith [show W*u≤W+u-1 by nlinarith only [P]]
    · linarith
  exact v.trans (small_power_slope d t0 t1)

theorem true_source_metric_defect (d:ℕ) {r s C a b:ℝ} (r0:0≤r) (sp:0<s) (cn:0≤C)
    (small:C*r≤1) (bp:0<b) (ab:a≤(1+C*r)^d*b) (ba:b≤(1+C*r)^d*a):
    let q:=r^2+s^2
    |(a/b-1)*((d:ℝ)*s^2*q^(-(d:ℝ)/2-1))|
      ≤ ((d:ℝ)^2*2^d*C)*r*q^(-(d:ℝ)/2):=by
  intro q
  have qp:0<q:=by dsimp only [q];positivity
  have rwq:q^(-(d:ℝ)/2-1)*q=q^(-(d:ℝ)/2):=by
    rw [←Real.rpow_add_one qp.ne'];congr 1;ring
  have rr:s^2*q^(-(d:ℝ)/2-1)≤q^(-(d:ℝ)/2):=by
    rw [←rwq,mul_comm (q^_)]
    exact mul_le_mul_of_nonneg_right (by dsimp only [q];linarith [sq_nonneg r]) (Real.rpow_nonneg qp.le _)
  have term:0≤(d:ℝ)*s^2*q^(-(d:ℝ)/2-1):=by positivity
  rw [abs_mul,abs_of_nonneg term]
  have z:=gram_ratio_error d bp (mul_nonneg cn r0) small ab ba
  calc
    _ ≤ ((d:ℝ)*2^d*(C*r))*((d:ℝ)*(s^2*q^(-(d:ℝ)/2-1))) := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right z term
    _ ≤ ((d:ℝ)*2^d*(C*r))*((d:ℝ)*q^(-(d:ℝ)/2)) := by gcongr
    _ = _ := by ring

#print axioms gram_ratio_error
#print axioms true_source_metric_defect
end KiwiLean.S0003

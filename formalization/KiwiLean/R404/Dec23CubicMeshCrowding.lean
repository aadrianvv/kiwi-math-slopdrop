import KiwiLean.R404.Dec23CrowdedComponentPrice
import KiwiLean.R404.TriangularPivotalUpperBasics
/-! Quantitative occupation of sites fooled by a different component approaching the same macroscopic cell. Only one-arm and ordinary annular one-arm estimates are used after the literal Bernoulli BK proof. In particular no alternating-arm comparison is postulated for these spurious sites. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Topology

theorem crowding_at_axial_scales {p:Icc (0:ℝ) 1}{r K:ℝ} (pow:ArmPower p r K)
    {s t:ℕ}(s2:2≤s)(st:s≤t)(range:(t:ℝ)≤2*r) {R:ℝ}(rp:0<R):
    R^armExponent*(siteLaw p).real (fullPlaneArm 0 (s-1)∩twinOpenAnnulus 0 s t)
      ≤K^3*((2*R*(s:ℝ))/(t:ℝ)^2)^armExponent:=by
  have K0:0≤K:=zero_le_one.trans pow.scale
  have sp:0<(s:ℝ):=by exact_mod_cast (show 0<s by omega)
  have tp:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  have lp:0<((s-1:ℕ):ℝ):=by exact_mod_cast (show 0<s-1 by omega)
  have a0:0≤armExponent:=by norm_num [armExponent]
  have low:1≤s-1:=by omega
  have lt':((s-1:ℕ):ℝ)≤2*r:=(show ((s-1:ℕ):ℝ)≤(t:ℝ) by exact_mod_cast (show s-1≤t by omega)).trans range
  have arm:=pow.one (s-1) low lt'
  have ann:=pow.annOne s t s2 st range
  have A0:=Real.rpow_nonneg lp.le (-armExponent)
  have B0:=Real.rpow_nonneg (div_nonneg sp.le tp.le) armExponent
  have H:=((inner_arm_times_two_outer p 0 s t).trans
    (mul_le_mul arm (pow_le_pow_left₀ measureReal_nonneg ann 2) (sq_nonneg _) (mul_nonneg K0 A0)))
  have half:(s:ℝ)≤2*((s-1:ℕ):ℝ):=by exact_mod_cast (show s≤2*(s-1) by omega)
  have eps:(((s-1:ℕ):ℝ))⁻¹≤2/(s:ℝ):=by
    apply (le_div_iff₀ sp).mpr
    change ((s-1:ℕ):ℝ)⁻¹*(s:ℝ)≤2
    simpa only [←div_eq_inv_mul,div_le_iff₀ lp] using half
  have raw:R*(((s-1:ℕ):ℝ))⁻¹*((s:ℝ)/(t:ℝ))*((s:ℝ)/(t:ℝ))≤2*R*(s:ℝ)/(t:ℝ)^2:=by
    calc _ ≤ R*(2/(s:ℝ))*((s:ℝ)/(t:ℝ))*((s:ℝ)/(t:ℝ)):=mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eps rp.le) (div_nonneg sp.le tp.le)) (div_nonneg sp.le tp.le)
         _ = _:=by field_simp [sp.ne',tp.ne']
  have E:R^armExponent*(K*((s-1:ℕ):ℝ)^(-armExponent)*(K*((s:ℝ)/(t:ℝ))^armExponent)^2)=
      K^3*(R*(((s-1:ℕ):ℝ))⁻¹*((s:ℝ)/(t:ℝ))*((s:ℝ)/(t:ℝ)))^armExponent:=by
    rw [Real.mul_rpow (by positivity) (div_nonneg sp.le tp.le),Real.mul_rpow (by positivity) (div_nonneg sp.le tp.le),
      Real.mul_rpow rp.le (inv_nonneg.mpr lp.le),Real.inv_rpow lp.le,Real.rpow_neg lp.le]
    ring
  exact ((mul_le_mul_of_nonneg_left H (Real.rpow_nonneg rp.le _)).trans_eq E).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) raw a0) (pow_nonneg K0 _))

theorem crowding_cubic_mesh {p:Icc (0:ℝ) 1}{r K:ℝ} (pow:ArmPower p r K)
    {s t:ℕ}(s2:2≤s)(st:s≤t)(range:(t:ℝ)≤2*r) {R b:ℝ}(rp:0<R)(bp:0<b)
    (inner:(s:ℝ)≤2*b^3*R) (outer:b*R≤16*(t:ℝ)):
    R^armExponent*(siteLaw p).real (fullPlaneArm 0 (s-1)∩twinOpenAnnulus 0 s t)
      ≤(K^3*1024^armExponent)*b^armExponent:=by
  have tt:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  have squared:=pow_le_pow_left₀ (mul_nonneg bp.le rp.le) outer 2
  have near:=mul_le_mul_of_nonneg_left inner (show 0≤2*R by positivity)
  have sq':2*R*(s:ℝ)≤1024*b*(t:ℝ)^2:=by
    nlinarith only [near,mul_le_mul_of_nonneg_left squared (show 0≤4*b by positivity)]
  have scale:2*R*(s:ℝ)/(t:ℝ)^2≤1024*b:=(div_le_iff₀ (sq_pos_of_pos tt)).mpr sq'
  have H:=(crowding_at_axial_scales pow s2 st range rp).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) scale (by norm_num [armExponent])) (pow_nonneg (zero_le_one.trans pow.scale) _))
  rwa [Real.mul_rpow (by norm_num:(0:ℝ)≤1024) bp.le,←mul_assoc] at H

#print axioms crowding_at_axial_scales
#print axioms crowding_cubic_mesh
end KiwiLean.R404.Triangular.RecordCross
end

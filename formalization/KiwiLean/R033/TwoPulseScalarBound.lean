import KiwiLean.R033.ClippedOpposite
import KiwiLean.R033.ClippedPhysicalReads
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem two_pulse_scalar_bound {ι:Type*}[Fintype ι](F:FBM (1/2))(w:F.Ω)(x u:ι→ℝ)
    {q r R J D H:ℝ}(qp:0<q)(cut:q<r)(cap:r≤q+q)(R0:0<R)(upper:q≤R)(rev:R≤J-r)
    (d0:0≤D)(h0:0≤H)(lo:∀j,q≤x j)(he:‖F.block q w‖≤sqrt q*H)
    (bridge:∀c:Bool,∀y∈Icc q r,|(∑j,jumpRead c (x j) (u j) y)-F.B (y-q) w|≤sqrt q*D)(t:ℝ):
    let E:=D+sqrt (q/R)*H
    |(∑j,if x j<r then pulse t (x j)*u j else 0)-brownianPulse F cut.le t w|≤sqrt 2*E*blockProfile (log q) t ∧
    |(∑j,if x j<r then pulse t (J-x j)*u j else 0)|≤2*sqrt 2*E*blockProfile (log R) t:=by
  let E:=D+sqrt (q/R)*H
  have B(closed:Bool)(y:ℝ)(hy:y∈Icc q r):|(∑i,jumpRead closed (x i) (u i) y)|≤sqrt q*(D+H):=by
    have G:|F.block q w (rescale q (y-q))|≤‖F.block q w‖:=(F.block q w).norm_coe_le_norm _
    rw [F.block_rescale qp (sub_nonneg.mpr hy.1) (by linarith only [hy.2,cap])] at G
    have Z:=abs_add_le ((∑i,jumpRead closed (x i) (u i) y)-F.B (y-q) w) (F.B (y-q) w)
    rw [sub_add_cancel] at Z
    exact Z.trans ((add_le_add (bridge closed y hy) (G.trans he)).trans_eq (mul_add ..).symm)
  have p0(s:ℝ):0≤blockProfile s t:=by unfold blockProfile;split <;>positivity
  have rr:0≤sqrt (q/R):=sqrt_nonneg _
  have re:sqrt q=sqrt R*sqrt (q/R):=by rw [Real.sqrt_div qp.le];field_simp
  have le1:sqrt (q/R)≤1:=by apply (Real.sqrt_le_one).mpr;exact (div_le_one R0).mpr upper
  have slack:sqrt (q/R)*(D+H)≤E:=by
    change _≤D+sqrt (q/R)*H
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left d0 le1) le_rfl
  constructor
  · have Fw:=clipped_forward_pulse F w x u cut lo (fun y hy=>bridge false y hy) t
    apply Fw.trans
    have T:=mul_le_mul (normalized_pulse_bound qp t) (show D≤E from le_add_of_nonneg_right (mul_nonneg rr h0)) d0 (mul_nonneg (sqrt_nonneg _) (p0 _))
    exact (by simpa only [E,mul_assoc,mul_left_comm,mul_comm] using T)
  · have Bw:=clipped_reverse_pulse x u cut lo (mul_nonneg (sqrt_nonneg q) (add_nonneg d0 h0)) B J t
    apply Bw.trans
    have I:=mul_le_mul_of_nonneg_right ((pulse_antitone t) rev) (mul_nonneg (by norm_num:0≤(2:ℝ)) (mul_nonneg (sqrt_nonneg q) (add_nonneg d0 h0)))
    have T:=mul_le_mul (normalized_pulse_bound R0 t) slack (mul_nonneg rr (add_nonneg d0 h0)) (mul_nonneg (sqrt_nonneg _) (p0 _))
    calc _ ≤ _:=I
         _ = 2*((pulse t R*sqrt R)*(sqrt (q/R)*(D+H))):=by rw [re];ring
         _ ≤ 2*((sqrt 2*blockProfile (log R) t)*E):=mul_le_mul_of_nonneg_left T (by norm_num)
         _ = _:=by ring
#print axioms two_pulse_scalar_bound
end KiwiLean.R033

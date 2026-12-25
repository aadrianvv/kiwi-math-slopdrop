import KiwiLean.R007.OrdinaryMacroCouplingRate
import KiwiLean.R007.TwoEndedPacketPrice
/-! Dividing the actual dyadic approximation price by the survival mass
leaves a quantity tending to zero, also for the final macroscopic cut.
This concerns the thermal two-wing Gaussian surrogate, not the unperturbed wall. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Filter Real
open scoped Topology

theorem macro_relative_rate (p:ℕ)(pp:0<p)(C S:ℝ)(s0:0≤S):
    Tendsto (fun m:ℕ=>2*((Nat.log 2 m:ℝ)+1)*(C*
      sqrt (S*((2*(m:ℝ))^((1/2:ℝ)-1/192))^(2*p)/(macroCeiling m)^(2*p))))
      atTop (𝓝 0):=by
  let a:ℝ:=1/2-1/192
  let q:ℝ:=1/384
  have pq:0<(p:ℝ)*q:=mul_pos (by exact_mod_cast pp) (by norm_num [q])
  let D:=2*C*sqrt S*((2:ℝ)^a)^p
  have H:=((dyadic_count_over_power pq).const_mul D)
  apply (show Tendsto (fun m:ℕ=>D*(((Nat.log 2 m:ℝ)+1)/(m:ℝ)^((p:ℝ)*q))) atTop (𝓝 0) by simpa using H).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m h
  have P:0<(m:ℝ):=by exact_mod_cast h
  have P2:0<((2:ℝ)*(m:ℝ))^a:=rpow_pos_of_pos (mul_pos (by norm_num) P) _
  have cm:0<macroCeiling m:=by dsimp only [macroCeiling];exact rpow_pos_of_pos P _
  have sr:=relaxed_packet_sqrt S ((2*(m:ℝ))^a) 1 (macroCeiling m) s0 P2.le zero_lt_one cm p 1
  simp only [pow_one,one_pow,mul_one,div_one] at sr
  have E:(2*(m:ℝ))^a / macroCeiling m=(2:ℝ)^a/(m:ℝ)^q:=by
    unfold macroCeiling
    rw [mul_rpow (by norm_num : (0:ℝ)≤2) P.le,
        show (1/2:ℝ)-1/384=a+q by norm_num [a,q],
        Real.rpow_add P]
    field_simp [(rpow_pos_of_pos P a).ne',(rpow_pos_of_pos P q).ne']
  have powid:((m:ℝ)^q)^p=(m:ℝ)^((p:ℝ)*q):=by
    rw [←Real.rpow_natCast,←Real.rpow_mul P.le,mul_comm q (p:ℝ)]
  change D*(((Nat.log 2 m:ℝ)+1)/(m:ℝ)^((p:ℝ)*q))=
    2*((Nat.log 2 m:ℝ)+1)*(C*sqrt (S*((2*(m:ℝ))^a)^(2*p)/(macroCeiling m)^(2*p)))
  rw [sr,show sqrt S/(macroCeiling m)^p*((2*(m:ℝ))^a)^p =
        sqrt S*(((2*(m:ℝ))^a/(macroCeiling m))^p) by rw [div_pow];ring,E,div_pow,powid]
  unfold D;ring
#print axioms macro_relative_rate
end KiwiLean.R007.BlockApprox

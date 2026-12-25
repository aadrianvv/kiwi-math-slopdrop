import KiwiLean.R007.PhysicalCutCensus
/-! Place both physical Gaussian errors into the SAME decaying packet
envelope: quadrature has constant unscaled moments; temperature costs
sqrt(n) L/M. Their gains are from opposite ends. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set MeasureTheory Filter Real Finset

def gaussianPacketScale (J s:ℕ)(g:ℝ):ℝ:=sqrt ((2:ℝ)^s)*g^(packetDepth J s)

theorem one_le_gaussianPacketScale {J s:ℕ}{g:ℝ}(hg:1/sqrt 2≤g)(g1:g≤1):
    1≤gaussianPacketScale J s g:=by
  have P:0<sqrt (2:ℝ):=sqrt_pos.mpr (by norm_num)
  have gp:0≤g:=(one_div_pos.mpr P).le.trans hg
  have a:(1/sqrt 2)^s≤g^(packetDepth J s):=
    (pow_le_pow_left₀ (one_div_pos.mpr P).le hg _).trans
      (pow_le_pow_of_le_one gp g1 (min_le_left ..))
  calc 1=(sqrt 2)^s*(1/sqrt 2)^s:=by rw [←mul_pow,mul_one_div_cancel P.ne',one_pow]
       _≤(sqrt 2)^s*g^(packetDepth J s):=mul_le_mul_of_nonneg_left a (pow_nonneg P.le _)
       _=gaussianPacketScale J s g:=by rw [gaussianPacketScale,square_root_dyadic]

theorem thermal_scale_le {J s n:ℕ}{M g:ℝ}(sJ:s≤J)(D:(2:ℝ)^J≤M)
    (nl:(n:ℝ)≤(2:ℝ)^s)(hg:(1/2:ℝ)≤g)(g1:g≤1):
    (((2:ℝ)^s)/M)*sqrt (n:ℝ)≤gaussianPacketScale J s g:=by
  have hp:0<M:=(pow_pos (by norm_num : (0:ℝ)<2) J).trans_le D
  have hJ:0<(2:ℝ)^J:=by positivity
  have shift:(2:ℝ)^J=2^s*2^(J-s):=by rw [←pow_add,Nat.add_sub_of_le sJ]
  have ratio:(2:ℝ)^s/M≤(1/2:ℝ)^(J-s):=by
    calc _≤(2:ℝ)^s/2^J:=div_le_div_of_nonneg_left (by positivity) hJ D
         _=(1/2:ℝ)^(J-s):=by rw [shift,one_div_pow];field_simp
  have gp:0≤g:=by linarith
  have decay:(1/2:ℝ)^(J-s)≤g^(packetDepth J s):=
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hg _).trans
      (pow_le_pow_of_le_one gp g1 (min_le_right ..))
  exact (mul_le_mul (ratio.trans decay) (sqrt_le_sqrt nl) (sqrt_nonneg _) (pow_nonneg gp _)).trans_eq (mul_comm ..)

theorem physical_packet_scale_escape {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)[IsFiniteMeasure ν]
    {m:ℕ}(B:PacketIndex m→Ω→ℝ){g r wall Z C S:ℝ}{p:ℕ}(g0:0≤g)(gr:g<r)(lp:0<wall)
    (pp:0<p)(z0:0≤Z)(c0:0≤C)(s0:0≤S)
    (cost:∀(b:PacketIndex m){x:ℝ},0<x→ν.real {w|x≤B b w}≤Z*C*
      Real.sqrt (S*(gaussianPacketScale (Nat.log 2 m) b.val g)^(2*p)/x^(2*p))):
    let J:=Nat.log 2 m
    ν.real (⋃b:PacketIndex m,{w|physicalCap J b.val wall r<B b w}) ≤
      Z*C*(sqrt S/wall^p)*2/(1-(g/r)^p):=by
  intro J
  let q:=(g/r)^p
  have rp:0<r:=g0.trans_lt gr
  have q0:0≤q:=pow_nonneg (div_nonneg g0 rp.le) _
  have q1:q<1:=pow_lt_one₀ (div_nonneg g0 rp.le) ((div_lt_one rp).mpr gr) pp.ne'
  let A:=fun b:PacketIndex m=>{z|physicalCap J b.val wall r<B b z}
  have bd(b:PacketIndex m):ν.real (A b)≤(Z*C*(sqrt S/wall^p))*q^(packetDepth J b.val):=by
    let d:=packetDepth J b.val
    let L:=sqrt ((2:ℝ)^b.val)
    have Lp:0<L:=sqrt_pos.mpr (by positivity)
    have P:0<physicalCap J b.val wall r:=mul_pos (mul_pos lp (pow_pos rp d)) Lp
    have M:=cost b P
    have algebra:S*(gaussianPacketScale J b.val g)^(2*p)/(physicalCap J b.val wall r)^(2*p)=
        S*(g^d)^(2*p)/(wall*r^d)^(2*p):=by
      change S*(L*g^d)^(2*p)/((wall*r^d)*L)^(2*p)=_
      simp only [mul_pow];field_simp [Lp.ne']
    have E:=relaxed_packet_sqrt S g r wall s0 g0 rp lp p d
    rw [algebra,E] at M
    have sub:A b⊆{z|physicalCap J b.val wall r≤B b z}:=by
      intro z h;change physicalCap J b.val wall r<B b z at h;exact h.le
    exact (measureReal_mono sub (measure_ne_top ν _)).trans (M.trans_eq (by dsimp only [q,d];ring))
  apply (measureReal_iUnion_fintype_le A).trans
  apply (sum_le_sum (s:=univ) (fun b _=>bd b)).trans
  rw [←mul_sum]
  have geo:(∑b:PacketIndex m,q^packetDepth J b.val)≤2/(1-q):=by
    change (∑b:Fin (J+1),q^packetDepth J b.val)≤_
    rw [Fin.sum_univ_eq_sum_range (fun b=>q^packetDepth J b)]
    exact packet_depth_series q q0 q1 J
  exact (mul_le_mul_of_nonneg_left geo (mul_nonneg (mul_nonneg z0 c0)
     (div_nonneg (sqrt_nonneg _) (pow_nonneg lp.le _)))).trans_eq (by dsimp only [q];ring)
#print axioms one_le_gaussianPacketScale
#print axioms thermal_scale_le
#print axioms physical_packet_scale_escape
end KiwiLean.R007.BlockApprox

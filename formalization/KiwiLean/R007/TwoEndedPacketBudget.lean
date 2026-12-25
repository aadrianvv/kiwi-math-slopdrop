import KiwiLean.R007.DyadicEndpointBudget
import Mathlib.MeasureTheory.Measure.Real
/-! All cuts at once from local rare-event costs. Reserve a slightly
slower exponential at BOTH endpoints and union-bound offending packets.
No independence between conditioned packets, or Minkowski under the
rare global law, is needed. The price is uniform in the full duration. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Finset MeasureTheory

def packetDepth (J t:ℕ):ℕ:=min t (J-t)

theorem packet_depth_series (q:ℝ)(q0:0≤q)(q1:q<1)(J:ℕ):
    (∑j∈range (J+1),q^packetDepth J j)≤2/(1-q):=by
  have reflect:(∑j∈range (J+1),q^(J-j))=∑j∈range (J+1),q^j:=by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect (fun j:ℕ=>q^j) (J+1)
  have both (j:ℕ):q^packetDepth J j≤q^j+q^(J-j):=by
    unfold packetDepth
    rcases le_total j (J-j) with h|h
    · rw [min_eq_left h];exact le_add_of_nonneg_right (pow_nonneg q0 _)
    · rw [min_eq_right h];exact le_add_of_nonneg_left (pow_nonneg q0 _)
  have h:=(sum_le_sum (s:=range (J+1)) (fun j _=>both j))
  rw [sum_add_distrib,reflect] at h
  exact h.trans ((add_le_add (finite_geometric_bound q q0 q1 _) (finite_geometric_bound q q0 q1 _)).trans_eq (by ring))

theorem packet_depth_convolution (a r:ℝ)(a0:0≤a)(ar:a<r)(r1:r≤1)(J t:ℕ)(ht:t≤J):
    (∑s∈range (J+1),a^nestDist s t*r^packetDepth J s)≤r^packetDepth J t*(2/(1-a/r)):=by
  have rp:0<r:=a0.trans_lt ar
  calc _≤∑s∈range (J+1),r^packetDepth J t*(a/r)^nestDist s t:=by
         apply sum_le_sum;intro s hs
         let d:=nestDist s t
         have rel:packetDepth J t≤packetDepth J s+d:=by
           unfold packetDepth d nestDist
           have:=mem_range.mp hs
           omega
         have L:=pow_le_pow_of_le_one rp.le r1 rel
         rw [pow_add] at L
         calc a^d*r^packetDepth J s=(a/r)^d*(r^packetDepth J s*r^d):=by rw [div_pow];field_simp [rp.ne']
              _≤(a/r)^d*r^packetDepth J t:=mul_le_mul_of_nonneg_left L (pow_nonneg (div_nonneg a0 rp.le) _)
              _=_:=mul_comm _ _
       _=_:=by rw [←mul_sum]
       _≤_:=mul_le_mul_of_nonneg_left (two_sided_geometric_bound _ (div_nonneg a0 rp.le) ((div_lt_one rp).mpr ar) J t ht)
          (pow_nonneg rp.le _)

theorem rare_packet_simultaneous {Ω:Type*} [MeasurableSpace Ω] (ν:Measure Ω)[IsFiniteMeasure ν]
    (J:ℕ)(H:ℕ→Ω→ℝ)(error:ℕ→Ω→ℝ)(a r wall Z C q:ℝ)
    (a0:0≤a)(ar:a<r)(r1:r≤1)(wall0:0≤wall)(z0:0≤Z)(c0:0≤C)(q0:0≤q)(q1:q<1)
    (add:∀t≤J,∀w,abs (error t w)≤∑s∈range (J+1),a^nestDist s t*H s w)
    (cost:∀s≤J, ν.real {w|wall*r^packetDepth J s<H s w}≤Z*C*q^packetDepth J s):
    ν.real {w|∃t≤J, wall*r^packetDepth J t*(2/(1-a/r))<abs (error t w)}≤Z*C*2/(1-q):=by
  classical
  let B:=fun s:ℕ=>{w|wall*r^packetDepth J s<H s w}
  have sub:{w|∃t≤J, wall*r^packetDepth J t*(2/(1-a/r))<abs (error t w)}⊆⋃s∈range (J+1),B s:=by
    rintro w ⟨t,ht,large⟩
    by_contra miss
    have hg(s:ℕ)(hs:s∈range (J+1)):H s w≤wall*r^packetDepth J s:=by
      apply le_of_not_gt; intro y;apply miss
      exact Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨hs,y⟩⟩
    apply large.not_ge
    refine (add t ht w).trans ?_
    calc _ ≤ ∑s∈range (J+1),wall*(a^nestDist s t*r^packetDepth J s):=by
            apply sum_le_sum;intro s hs
            exact (mul_le_mul_of_nonneg_left (hg s hs) (pow_nonneg a0 _)).trans_eq (by ring)
         _ = _ := (mul_sum ..).symm
         _ ≤ wall*(r^packetDepth J t*(2/(1-a/r))):=
            mul_le_mul_of_nonneg_left (packet_depth_convolution a r a0 ar r1 J t ht) wall0
         _ = _ := by ring
  refine (measureReal_mono sub (measure_ne_top ν _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc _≤∑s∈range (J+1),(Z*C)*q^packetDepth J s:=by
          apply sum_le_sum;intro s hs;exact cost s (by have:=mem_range.mp hs;omega)
       _ = (Z*C)*∑s∈range (J+1),q^packetDepth J s:=(mul_sum ..).symm
       _ ≤ (Z*C)*(2/(1-q)):=mul_le_mul_of_nonneg_left (packet_depth_series q q0 q1 J) (mul_nonneg z0 c0)
       _ = _:=by ring
#print axioms rare_packet_simultaneous
end KiwiLean.R007.BlockApprox

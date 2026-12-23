import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
/-! Adaptive finite-cluster transcripts. A record with o occupied and c
vacant revealed sites has likelihood (1+u)^o (1-u)^c relative to the
fair law. Normalization at every bias forces E[o]=E[c] at criticality.
Hellinger coarsening then costs only that expected revealed volume,
not the area of the full board or a logarithm of the event probability. -/
noncomputable section
namespace KiwiLean.R404.ExposureEntropy
open Real Set Filter
open scoped BigOperators Topology

def tilt (o c:ℕ)(u:ℝ):ℝ:=(1+u)^o*(1-u)^c

theorem fair_score {α:Type*}[Fintype α](a:α→ℝ)(o c:α→ℕ)
    (norm:∀u:ℝ,|u|<1→∑i,a i*tilt (o i) (c i) u=1):
    ∑i,a i*(o i:ℝ)=∑i,a i*(c i:ℝ):=by
  have H(i:α):HasDerivAt (fun u:ℝ=>a i*tilt (o i) (c i) u) (a i*((o i:ℝ)-(c i:ℝ))) 0:=by
    let x:=((hasDerivAt_id (0:ℝ)).const_add 1).pow (o i)
    let y:=((hasDerivAt_id (0:ℝ)).const_sub 1).pow (c i)
    simpa [tilt,sub_eq_add_neg] using (x.mul y).const_mul (a i)
  have D:=HasDerivAt.fun_sum (u:=(Finset.univ:Finset α)) (A:=fun i u=>a i*tilt (o i) (c i) u)
    (A':=fun i=>a i*((o i:ℝ)-(c i:ℝ))) (x:=0) (fun i _=>H i)
  have near:(fun u:ℝ=>∑i,a i*tilt (o i) (c i) u)=ᶠ[𝓝 0] (fun _=>1):=by
    filter_upwards [Ioo_mem_nhds (a:=(-1:ℝ)) (b:=1) (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)] with u hr
    exact norm u (abs_lt.mpr hr)
  have zero:∑i,a i*((o i:ℝ)-(c i:ℝ))=0:=(D.congr_of_eventuallyEq near.symm).unique (hasDerivAt_const (0:ℝ) 1)
  simp_rw [mul_sub] at zero
  rw [Finset.sum_sub_distrib] at zero
  exact sub_eq_zero.mp zero

private theorem projected {α:Type*}(S:Finset α)(p q:α→ℝ)(p0:∀i,0≤p i)(q0:∀i,0≤q i):
    (Real.sqrt (∑i∈S,p i)-Real.sqrt (∑i∈S,q i))^2≤∑i∈S,(Real.sqrt (p i)-Real.sqrt (q i))^2:=by
  have CS:=Real.sum_sqrt_mul_sqrt_le S p0 q0
  have se:∑i∈S,(Real.sqrt (p i)-Real.sqrt (q i))^2=(∑i∈S,p i)+(∑i∈S,q i)-2*(∑i∈S,Real.sqrt (p i)*Real.sqrt (q i)):=by
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    nlinarith only [Real.sq_sqrt (p0 i),Real.sq_sqrt (q0 i)]
  rw [se]
  nlinarith only [CS,Real.sq_sqrt (Finset.sum_nonneg (s:=S) (fun i _=>p0 i)),Real.sq_sqrt (Finset.sum_nonneg (s:=S) (fun i _=>q0 i))]

private theorem affinity_atom (o c:ℕ){u:ℝ}(p:0<1+u)(q:0<1-u):
    1+((o:ℝ)*Real.log (1+u)+(c:ℝ)*Real.log (1-u))/2 ≤ Real.sqrt (tilt o c u):=by
  have pos:0<tilt o c u:=mul_pos (pow_pos p _) (pow_pos q _)
  have logt:Real.log (tilt o c u)=(o:ℝ)*Real.log (1+u)+(c:ℝ)*Real.log (1-u):=by
    rw [tilt,Real.log_mul (pow_pos p _).ne' (pow_pos q _).ne',Real.log_pow,Real.log_pow]
  have z:=Real.add_one_le_exp (Real.log (tilt o c u)/2)
  rw [Real.exp_half,Real.exp_log pos,logt] at z
  linarith only [z]

theorem record_hellinger {α:Type*}[Fintype α](a:α→ℝ)(a0:∀i,0≤a i)(o c:α→ℕ)
    (norm:∀u:ℝ,|u|<1→∑i,a i*tilt (o i) (c i) u=1)
    (S:Finset α){u:ℝ}(small:|u|≤1/2):
    (Real.sqrt (∑i∈S,a i*tilt (o i) (c i) u)-Real.sqrt (∑i∈S,a i))^2 ≤
      2*u^2*(∑i,a i*(o i:ℝ)):=by
  have up:=abs_le.mp small
  have p:0<1+u:=by linarith only [up.1]
  have q:0<1-u:=by linarith only [up.2]
  let b(i:α):=a i*tilt (o i) (c i) u
  have g(i:α):0≤tilt (o i) (c i) u:=mul_nonneg (pow_nonneg p.le _) (pow_nonneg q.le _)
  have b0(i:α):0≤b i:=mul_nonneg (a0 i) (g i)
  have pia:∑i,a i=1:=by simpa [tilt] using norm 0 (by norm_num)
  have pib:∑i,b i=1:=norm u (small.trans_lt (by norm_num))
  let m:=∑i,a i*(o i:ℝ)
  have m0:0≤m:=Finset.sum_nonneg (fun i _=>mul_nonneg (a0 i) (Nat.cast_nonneg _))
  have bal:(∑i,a i*(c i:ℝ))=m:=(fair_score a o c norm).symm
  have atom (i:α): (Real.sqrt (b i)-Real.sqrt (a i))^2 ≤ b i-a i-
      (a i*(o i:ℝ)*Real.log (1+u)+a i*(c i:ℝ)*Real.log (1-u)):=by
    have mul:=mul_le_mul_of_nonneg_left (affinity_atom (o i) (c i) p q) (a0 i)
    have root:Real.sqrt (a i)*Real.sqrt (b i)=a i*Real.sqrt (tilt (o i) (c i) u):=by
      rw [show b i=a i*tilt (o i) (c i) u from rfl,Real.sqrt_mul (a0 i),←mul_assoc,Real.mul_self_sqrt (a0 i)]
    nlinarith only [mul,root,Real.sq_sqrt (b0 i),Real.sq_sqrt (a0 i)]
  have sum:∑i,(Real.sqrt (b i)-Real.sqrt (a i))^2 ≤ -m*Real.log (1-u^2):=by
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>atom i)).trans_eq
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,
        pib,pia,bal,show (∑i,a i*(o i:ℝ))=m from rfl,show 1-u^2=(1+u)*(1-u) by ring,Real.log_mul p.ne' q.ne']
    ring
  have u2:u^2≤1/4:=by nlinarith only [sq_abs u,(sq_le_sq₀ (abs_nonneg u) (by norm_num : (0:ℝ)≤1/2)).mpr small]
  have denom:0<1-u^2:=by linarith only [u2]
  have rat:(1-u^2)⁻¹-1 ≤ 2*u^2:=by
    rw [inv_eq_one_div,sub_le_iff_le_add,div_le_iff₀ denom]
    nlinarith only [sq_nonneg u,mul_nonneg (sq_nonneg u) (show 0≤1-2*u^2 by linarith only [u2])]
  have logbound:-Real.log (1-u^2)≤2*u^2:=by linarith only [Real.one_sub_inv_le_log_of_pos denom,rat]
  apply (projected S b a b0 a0).trans
  apply (Finset.sum_le_univ_sum_of_nonneg (fun i=>sq_nonneg (Real.sqrt (b i)-Real.sqrt (a i)))).trans
  apply sum.trans
  simpa only [neg_mul,mul_neg,mul_comm m] using mul_le_mul_of_nonneg_right logbound m0

#print axioms fair_score
#print axioms record_hellinger
end KiwiLean.R404.ExposureEntropy
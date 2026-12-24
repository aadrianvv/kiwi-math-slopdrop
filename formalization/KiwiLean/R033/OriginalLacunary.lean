import KiwiLean.R033.ActualLacunary
import KiwiLean.R033.IIDCovariance
import Mathlib.Probability.HasLaw
/-! An original-space, finite-degree, continuum exponential
anticoncentration theorem: no Gaussian, bounded density, symmetry, or
moment hypothesis. A compact set may straddle zero, provided it avoids it. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal Topology
theorem kac_exponential_contact {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (nc:∀c:ℝ,¬((fun x:ℝ=>x) =ᵐ[ν] fun _=>c))
    (X:ℕ→Ω→ℝ) (ind:iIndepFun X μ) (iid:∀i,HasLaw (X i) ν μ) {r:ℝ} (r0:0≤r) (r1:r<1):
    ∃k:ℕ,0<k ∧ Even k ∧ ∃a θ:ℝ,0<a ∧ 0<θ ∧ θ<1 ∧ ∀(N n:ℕ),k*N≤n→
    ∀(I:Set ℝ),IsCompact I→∀{d δ:ℝ},0≤d→d≤r→(∀x∈I,d≤|x| ∧ |x|≤r)→2*δ<(a/2)*d^(k*N)→
    μ.real {ω|(∀x∈I,-δ≤(kac n (fun i=>X i ω)).eval x)∧∃x∈I,(kac n (fun i=>X i ω)).eval x≤δ} ≤ θ^N:=by
  obtain ⟨a,ha,hp⟩:=bounded_pair_separation ν nc
  have pow0:Tendsto (fun j:ℕ=>r^j) atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1
  obtain ⟨j,hj⟩:=eventually_atTop.1 ((tendsto_order.1 pow0).2 (1/11:ℝ) (by norm_num))
  let k:=2*(j+1)
  have hk:0<k:=by dsimp only [k];omega
  have ke:Even k:=⟨j+1,by dsimp only [k];omega⟩
  have sm:r^k≤1/11:=(hj k (by dsimp only [k];omega)).le
  have thin:2*(5*a)*r^k≤a*(1-r^k):=by nlinarith only [mul_le_mul_of_nonneg_left sm ha.le]
  let p:=(ν.prod ν).real (boundedGood a (5*a))
  have p1:p≤1:=measureReal_le_one
  refine ⟨k,hk,ke,a,1-p/2,ha,by linarith only [p1],by change 0<p at hp;linarith only [hp],?_⟩
  intro N n kn I hI d δ hd dr rng gap
  let f:=fun ω (i:Fin n)=>X i ω
  have law:HasLaw f (Measure.pi (fun _:Fin n=>ν)) μ:=(ind.precomp (g:=fun i:Fin n=>i.val) Fin.val_injective).hasLaw_pi (fun i=>iid i.val)
  have eq (w x):finiteKac n (f w) x=(kac n (fun i=>X i w)).eval x:=by
    unfold finiteKac;rw [kac_eval,Fin.sum_univ_eq_sum_range (fun j=>X j w*x^j) n]
  have P:=law.measureReal_eq (p:=fun v=>v∈kacNear n I δ) (kacNear_closed n I hI δ).measurableSet
  simp only [kacNear,Set.mem_ofPred,eq] at P
  exact P.trans_le (finite_kac_lacunary ν hk ke N n kn I hI ha (by positivity) hd dr r1 rng thin gap)
#print axioms kac_exponential_contact
end KiwiLean.R033

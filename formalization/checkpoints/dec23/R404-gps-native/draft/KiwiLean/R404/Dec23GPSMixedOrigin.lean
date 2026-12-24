import KiwiLean.R404.Dec23GPSMixedRecurrence
import KiwiLean.R404.Dec23GPSFrozenCenterCore
import KiwiLean.R404.Dec23GPSHalfPowerScales

/-! The truncated three-zone mixed-exponent sum at the original microscopic
site. Multiplying by the physical number of fired sites leaves a square-root
gain in the macroscopic importance aperture, even with no sharp moving-inner
estimate. All point-events below are the original Bernoulli lattice events. -/
noncomputable section
open Real Set Function Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks GPSScale

theorem finite_origin_half_power (q:Bias) (fee:finiteFee half q) {A:ℝ} (A1:1≤A)
    (j K k:ℕ) (kp:1≤k) (places:k<2^(K+1)) (kt:4*k<2^j) (kj:K≤j)
    (bound:∀u≤j,∀v,normRow 2 alpha half q v u≤2*A):
    GPSPlane.originRisk k (2^j) q≤(25*alpha^8*(2*A)^3/(gamma-1))*q.val*(1/(2:ℝ)^j)*gamma^(K+1):=by
  obtain ⟨cd,_,gg,g1⟩:=mixed_choices
  have ap:0<alpha:=by unfold alpha;positivity
  let μ:=(siteLaw half).prod (siteLaw q)
  have ident:GPSPlane.angularRisk 0 (2^j) (importantSites k) =
      {b:Config×Config|wildcard 0 0 (2^j) b.1 b.2 ∧ ¬wildcard 0 0 k b.1 (fun _=>false)}:=by
    ext b;rw [mem_ofPred_eq,wildcard_center,frozen_center];exact and_comm
  change μ.real (GPSPlane.angularRisk 0 (2^j) (importantSites k))≤_
  rw [ident]
  apply (fee (s:=0) (S:=0) (T:=k) (t:=2^j) (by decide) kp kt).trans
  let W:=mixedWeight 2 alpha half q 0 j
  let X:=normRow 2 alpha half q
  have n0 (v u:ℕ):0≤X v u:=zero_le_one.trans (le_max_left _ _)
  have q0:0≤q.val:=q.property.1
  have W0 (n:ℕ):0≤W n:=by
    change 0≤q.val*(alpha^0/(2:ℝ)^j)*alpha^8*(2/(alpha*alpha))^n*X 0 (n-3)*X 0 (n-3)*X (n+2) j
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (n0 _ _)) (n0 _ _)) (n0 _ _)
  have hit (z:middleSites 0 k):shellFee half q z (2^idx z) 0 (2^j)≤W (idx z):=
    (fee_mono_center half q z _ _).trans (mixed_weight (by norm_num) cd half q 0 j (idx z) z)
  refine (Finset.sum_le_sum (fun z _=>hit z)).trans ((dyadic_sum _ _ (K+1) places _ W0).trans ?_)
  let cap:=25*alpha^8*q.val*(1/(2:ℝ)^j)
  have cap0:0≤cap:=by dsimp only [cap];positivity
  have g0:0≤gamma:=(zero_lt_one.trans g1).le
  have each (n:ℕ) (hn:n∈range (K+1)):25*4^n*W n≤cap*(2*A)^3*gamma^n:=by
    have ns:n-3≤j:=by have:=mem_range.mp hn;omega
    have x:=bound _ ns 0;have y:=bound j le_rfl (n+2)
    have E:gamma=4*(2/(alpha*alpha)):=by rw [gg];ring
    calc _ = cap*gamma^n*X 0 (n-3)*X 0 (n-3)*X (n+2) j:=by
           change 25*4^n*(q.val*(alpha^0/(2:ℝ)^j)*alpha^8*(2/(alpha*alpha))^n*X 0 (n-3)*X 0 (n-3)*X (n+2) j)=_
           rw [E,mul_pow];dsimp only [cap];ring
         _ ≤ cap*gamma^n*(2*A)*(2*A)*(2*A):=by gcongr <;> first | exact n0 _ _ | exact x | exact y | positivity
         _ = _:=by ring
  apply (Finset.sum_le_sum each).trans
  rw [←Finset.mul_sum]
  have geom:(∑n∈range (K+1),gamma^n)≤gamma^(K+1)/(gamma-1):=by
    rw [le_div_iff₀ (sub_pos.mpr g1),geom_sum_mul];linarith
  apply (mul_le_mul_of_nonneg_left geom (mul_nonneg cap0 (pow_nonneg (by linarith only [A1]) _))).trans_eq
  dsimp only [cap];ring

#print axioms finite_origin_half_power
end KiwiLean.R404.Triangular.GPSLocal

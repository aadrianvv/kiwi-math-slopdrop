import KiwiLean.R033.WindowBarrierPrice
import KiwiLean.R007.GaussianManyBlocks
import KiwiLean.R007.ClippedGeometricBudget
/-! Relative price of an endpoint perturbation for the actual Kac reference.
The bound is polynomial in its amplitude and independent of window length.
It also allows arbitrary extra constraints (zone >= n) and arbitrary
countable tests, so it compares against the genuinely rare outside event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory ProbabilityTheory Set Real Finset
open scoped ENNReal
theorem window_grouped_prices : ∃ K:ℝ,0≤K ∧ ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:PathLaw (windowKernel a b))
    {ι:Type} [Countable ι] (t k:ι→ℝ) (zone:ι→ℕ) (u e:ℕ→ℝ) (n:ℕ),
    (∀i,zone i<n→t i∈Icc (u (zone i)) (u (zone i)+1))→
    (∀i,zone i<n→a≤exp (t i) ∧ exp (t i)≤b)→(∀i,zone i<n→0≤k i)→(∀j<n,0≤e j)→
    Q.μ.real {w|∀i,Q.X (t i) w≤k i+if zone i<n then e (zone i) else 0} ≤
      exp (K*∑j∈range n,min (e j) 1) * Q.μ.real {w|∀i,Q.X (t i) w≤k i} := by
  obtain ⟨L⟩:=path_exists continuous_stationary_reference
  obtain ⟨p,hp,p1,W⟩:=bounded_negative_countable L
  refine ⟨-log p,neg_nonneg.mpr (log_nonpos hp.le p1),?_⟩
  intro a b ha hab Q ι _ t k zone u e n loc band hk he
  apply KiwiLean.R007.Gaussian.finite_block_comparison Q.gaussian Q.meas Q.mean
    (window_cov_nonneg (show a<b by linarith only [ha,hab]) Q) t k zone e n hk he hp p1
  intro j hj
  apply W ha hab Q (u j) (fun i:{i // zone i=j}=>t i)
  · intro i
    have I:=loc i.val (by simpa only [i.property] using hj)
    simpa only [i.property] using I
  · intro i
    exact band i.val (by simpa only [i.property] using hj)

theorem kac_soft_wall_polynomial {η:ℝ} (hη:0<η) : ∃ K A:ℝ,0≤K ∧ 0<A ∧
  ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:PathLaw (windowKernel a b)) {ι:Type} [Countable ι]
    (t k:ι→ℝ) (zone:ι→ℕ) (u:ℕ→ℝ) (n:ℕ) {D:ℝ},0≤D→
    (∀i,zone i<n→t i∈Icc (u (zone i)) (u (zone i)+1))→
    (∀i,zone i<n→a≤exp (t i) ∧ exp (t i)≤b)→(∀i,zone i<n→0≤k i)→
    Q.μ.real {w|∀i,Q.X (t i) w≤k i+if zone i<n then D*(exp (-η))^(zone i) else 0} ≤
      (A*(1+D)^K) * Q.μ.real {w|∀i,Q.X (t i) w≤k i} := by
  obtain ⟨K,hK,S⟩:=window_grouped_prices
  refine ⟨K/η,exp (K*(1+1/(1-exp (-η)))),div_nonneg hK hη.le,exp_pos _,?_⟩
  intro a b ha hab Q ι _ t k z u n D hD loc band hk
  let e:=fun j:ℕ=>D*(exp (-η))^j
  have P:=S ha hab Q t k z u e n loc band hk (fun j _=>mul_nonneg hD (pow_nonneg (exp_pos _).le _))
  apply P.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  have bd:=KiwiLean.R007.Gaussian.clipped_exponential_budget hD hη n
  apply (exp_le_exp.mpr (mul_le_mul_of_nonneg_left bd hK)).trans_eq
  rw [rpow_def_of_pos (show 0<1+D by linarith),←exp_add]
  congr 1;ring
#print axioms window_grouped_prices
#print axioms kac_soft_wall_polynomial
end KiwiLean.R033

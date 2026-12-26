import KiwiLean.R007.GaussianManyBlocks
import KiwiLean.R007.ClippedGeometricBudget
/-! An arbitrary-depth shell theorem. Finite white-noise covariance, and
whether distance is measured from an endpoint or a packet, play no role
after the uniform unit-cost transfer has been justified. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal
theorem geometric_zone_price {Ω ι τ:Type} [MeasurableSpace Ω] [Countable ι]
    {P:Measure Ω} [IsProbabilityMeasure P] {X:τ→Ω→ℝ} (hg:IsGaussianProcess X P)
    (hm:∀s,Measurable (X s)) (cen:∀s,(∫w,X s w ∂P)=0) (cov:∀s u,0≤cov[X s,X u;P])
    {p T η D:ℝ} (hp:0<p) (p1:p≤1) (hη:0<η) (hD:0≤D) (t:ι→τ) (k d:ι→ℝ)
    (hk:∀i,0≤k i) (hd:∀i,d i∈Icc 0 T)
    (support:∀j:ℕ,p≤P.real {w|∀i:{i//⌊d i⌋₊=j},X (t i) w≤ -1}) :
    P.real {w|∀i,X (t i) w≤k i+D*exp (-η*d i)} ≤
      exp ((-log p)*(1+1/(1-exp (-η))))*(1+D)^((-log p)/η)*P.real {w|∀i,X (t i) w≤k i} := by
  let c:ℝ:=-log p
  let L:=1+1/(1-exp (-η))
  have hc:0≤c:=neg_nonneg.mpr (log_nonpos hp.le p1)
  let zone (i : ι) := ⌊d i⌋₊
  let n := ⌊T⌋₊+1
  let e (j : ℕ) := D * (exp (-η))^j
  have inside (i : ι) : zone i<n := Nat.lt_succ_of_le (Nat.floor_mono (hd i).2)
  have scalar (i : ι) : D*exp (-η*d i) ≤ e (zone i) := by
    apply mul_le_mul_of_nonneg_left _ hD
    rw [← exp_nat_mul]
    apply exp_le_exp.mpr
    rw [mul_comm (zone i : ℝ)]
    exact mul_le_mul_of_nonpos_left (Nat.floor_le (hd i).1) (neg_nonpos.mpr hη.le)
  have S := finite_block_comparison hg hm cen cov t k zone e n
    (fun i _=>hk i) (fun j _=>mul_nonneg hD (pow_nonneg (exp_pos _).le j)) hp p1 (fun j _=>support j)
  have M := clipped_exponential_budget hD hη n
  apply (measureReal_mono (s₂:={w | ∀ i, X (t i) w ≤ k i + if zone i<n then e (zone i) else 0}) ?_ (measure_ne_top P _)).trans
  · refine S.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
    calc
      _ ≤ exp (c*(log (1+D)/η+1+1/(1-exp (-η)))) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left M hc)
      _ = exp (c*L)*(1+D)^(c/η) := by
        rw [Real.rpow_def_of_pos (by positivity : 0<1+D),←exp_add]
        dsimp [L];congr 1;ring
  · intro w hw i
    rw [ite_eq_left (inside i)]
    exact (hw i).trans ((by linarith only [scalar i] : k i+D*exp (-η*d i) ≤ k i+e (zone i)))

#print axioms geometric_zone_price
end KiwiLean.R007.Gaussian

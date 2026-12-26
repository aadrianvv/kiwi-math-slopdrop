import KiwiLean.R007.SurvivalGram
/-! An arbitrary rare-event family vanishes if each large window forces
a sufficiently sparse standardized Gaussian array to be nonpositive.
All n-dependent choices are made *before* taking the window limit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal Topology

theorem sparse_survival_criterion {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    (A:ℝ→Set Ω) (m:∀t,MeasurableSet (A t)) (X:∀n:ℕ,Fin n→Lp ℝ 2 P)
    (law:∀n i,HasLaw ⇑(X n i) (gaussianReal 0 1) P)
    (normsq:∀n:ℕ,0<n → ‖∑i,X n i‖^2≤2*(n:ℝ))
    (mon:∀n:ℕ,∀ᶠ t in atTop,∀i w,w∈A t → X n i w≤0) :
    Tendsto (fun t=>P.real (A t)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr;intro ε ep0
  let e:=ε/2
  have ep:0<e:=half_pos ep0
  obtain ⟨n,B⟩:=exists_nat_gt ((2:ℝ)/e^4)
  have np:(0:ℝ)<n:=lt_trans (by positivity) B
  have nn:0<n:=by exact_mod_cast np
  have strict:‖∑i,X n i‖ < (n:ℝ)*e^2 := by
    have d:=(div_lt_iff₀ (show 0<e^4 by positivity)).mp B
    have dn:=mul_lt_mul_of_pos_left d np
    apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith only [dn,normsq n nn]
  filter_upwards [mon n] with t test
  have L:=(survival_gram_bound (X n) (m t) (law n) test ep).trans_lt strict
  have small:P.real (A t)-e<e := by
    by_contra! H
    have Q:=mul_le_mul_of_nonneg_left H ((mul_pos np ep).le)
    nlinarith only [Q,L]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤P.real (A t) from ENNReal.toReal_nonneg)]
  dsimp [e] at small;linarith
#print axioms sparse_survival_criterion
end KiwiLean.R007.Gaussian

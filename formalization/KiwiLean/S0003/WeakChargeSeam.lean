import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! Quantitative disappearance of the point charge of a lower-order flux.
It applies directly to the derivative of a smooth cutoff around the pole;
there is no regularity or spherical symmetry assumption on the test or
the flux in the annulus. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Metric MeasureTheory Real Set Filter
open scoped ENNReal Topology
variable {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem annular_flux_defect (μ:Measure H) [μ.IsAddHaarMeasure] {ε α A C:ℝ}
    (ep:0<ε) (a0:0≤A) (c0:0≤C) (ad:α≤(Module.finrank ℝ H:ℝ)-1)
    (test:H→H→L[ℝ]ℝ) (flux:H→H) (S:Set H)
    (loc:∀x∈S,ε≤‖x‖ ∧ ‖x‖≤2*ε)
    (sl:∀x∈S,‖test x‖≤C/ε)
    (fb:∀x∈S,‖flux x‖≤A*‖x‖^(1-(Module.finrank ℝ H:ℝ)+α)) :
    |∫x in S,test x (flux x) ∂μ| ≤ (C*A*2^Module.finrank ℝ H*μ.real (closedBall (0:H) 1))*ε^α:=by
  let d:=Module.finrank ℝ H
  let γ:ℝ:=1-(d:ℝ)+α
  have gn:γ≤0:=by dsimp only [γ,d];linarith
  have sub:S⊆closedBall (0:H) (2*ε):=fun x hx=>by simpa only [mem_closedBall,dist_zero_right] using (loc x hx).2
  have price (x:H) (hx:x∈S):‖test x (flux x)‖≤(C/ε)*(A*ε^γ):=by
    have rr:=Real.rpow_le_rpow_of_nonpos ep (loc x hx).1 gn
    have v:‖flux x‖≤A*ε^γ:=(fb x hx).trans (mul_le_mul_of_nonneg_left rr a0)
    exact ((test x).le_opNorm _).trans (mul_le_mul (sl x hx) v (norm_nonneg _) (div_nonneg c0 ep.le))
  have bb:μ (closedBall (0:H) (2*ε))<⊤:=isCompact_closedBall _ _ |>.measure_lt_top
  have bound:=norm_setIntegral_le_of_norm_le_const ((measure_mono sub).trans_lt bb) price
  rw [Real.norm_eq_abs] at bound
  apply bound.trans
  calc
    _ ≤ ((C/ε)*(A*ε^γ))*μ.real (closedBall (0:H) (2*ε)):=
      mul_le_mul_of_nonneg_left (measureReal_mono sub bb.ne) (by positivity)
    _ = _ :=by
      rw [Measure.addHaar_real_closedBall' _ _ (by positivity),mul_pow]
      have id:ε^γ*(ε^(d:ℕ))=ε*ε^α:=by
        rw [←Real.rpow_natCast,←Real.rpow_add ep,show γ+(d:ℝ)=1+α by dsimp only [γ];ring,
          Real.rpow_add ep,Real.rpow_one]
      change (C/ε*(A*ε^γ))*(2^d*ε^d*μ.real (closedBall (0:H) 1))=_
      field_simp [ep.ne']
      linear_combination C*A*2^d*μ.real (closedBall (0:H) 1)*id

#print axioms annular_flux_defect
end KiwiLean.S0003

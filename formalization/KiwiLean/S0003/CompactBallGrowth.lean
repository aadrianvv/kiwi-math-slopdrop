import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic
/-! Close a uniform polynomial volume-growth inequality from actual local
moving-center estimates. Radii exceeding a chart radius are paid for by
the true total mass; no global doubling assumption is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Metric MeasureTheory Set
open scoped ENNReal Topology
variable {M:Type*} [MetricSpace M] [MeasurableSpace M] [CompactSpace M]

theorem compact_ball_growth (ν:Measure M) [IsFiniteMeasure ν] (d:ℕ)
    (localBound:∀o:M,∃b C:ℝ,0<b ∧ 0≤C ∧ ∀p∈ball o b,∀s:ℝ,0<s→s≤b→
      ν (closedBall p s)≤ENNReal.ofReal (C*s^d)):
    ∃A:ℝ,0≤A ∧ ∀p:M,∀s:ℝ,0<s→ν (closedBall p s)≤ENNReal.ofReal (A*s^d):=by
  classical
  choose b C bp cp bound using localBound
  obtain ⟨S,_,cover⟩:=isCompact_univ.elim_nhds_subcover (fun o:M=>ball o (b o))
    (fun o _=>ball_mem_nhds _ (bp o))
  let T:=ν.real univ
  let H:=fun o:M=>C o+T/(b o)^d
  have t0:0≤T:=ENNReal.toReal_nonneg
  have hn:∀o,0≤H o:=fun o=>add_nonneg (cp o) (div_nonneg t0 (pow_nonneg (bp o).le _))
  refine ⟨∑o∈S,H o,Finset.sum_nonneg (fun o _=>hn o),?_⟩
  intro p s sp
  obtain ⟨o,os,inside⟩:=mem_iUnion₂.mp (cover (mem_univ p))
  have hs:H o≤∑i∈S,H i:=Finset.single_le_sum (f:=H) (fun i _=>hn i) os
  have small:C o≤H o:=le_add_of_nonneg_right (div_nonneg t0 (pow_nonneg (bp o).le _))
  by_cases cut:s≤b o
  · exact (bound o p inside s sp cut).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (small.trans hs) (pow_nonneg sp.le _)))
  · have op:0<(b o)^d:=pow_pos (bp o) _
    have hh:T≤H o*s^d:=by
      calc
        T = (T/(b o)^d)*(b o)^d := (div_mul_cancel₀ _ op.ne').symm
        _ ≤ H o*s^d:=mul_le_mul (le_add_of_nonneg_left (cp o))
          (pow_le_pow_left₀ (bp o).le (le_of_not_ge cut) d) op.le (hn o)
    calc
      _ ≤ ν univ:=measure_mono (subset_univ _)
      _ = ENNReal.ofReal T:=(ENNReal.ofReal_toReal (measure_ne_top ν univ)).symm
      _ ≤ _:=ENNReal.ofReal_le_ofReal (hh.trans (mul_le_mul_of_nonneg_right hs (pow_nonneg sp.le _)))

#print axioms compact_ball_growth
end KiwiLean.S0003

import KiwiLean.R404.DriveArcShield

/-! A single fresh estimate protects the entire interval of stages
between two angular cutoffs. The inner bound propagates forward by
Schwarz contraction. The outer bound comes from exact preservation. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

namespace TrackArc
open ChartPlan
variable {U : Set Site} {ε K A M b p : ℝ} {P : ChartPlan U ε K A M b}
    (T : TrackArc P p) (d : ℝ)


local notation "crit" => siteLaw critical
local notation "Idx" => Fin (U.ncard+1) × Fin P.width

def actual (ω : Config) :=
  (P.charts P.first).relative '' tileRegion ((T.mark P.first).body ω)

theorem upper (ω : Config) (low : 40*mesh ε ≤ d) {j : ℕ} (hj : j ≤ T.hit ω d) :
    T.actual ω ⊆ ChartPlan.back P ω 0 j '' ball 0 1 := by
  let D := P.charts P.first
  let E := ChartPlan.chart P ω j
  unfold actual
  rw [← T.preserved ω d low hj]
  rintro _ ⟨z,hz,rfl⟩
  have inside := tileRegion_mono (inside _ _ _) hz
  have inv : ‖D.d⁻¹‖ = 1 := by rw [norm_inv,D.unit,inv_one]
  refine ⟨D.d⁻¹*E.project z,rotate_in inv (mem_ball_zero_iff.mp (E.onto inside)),?_⟩
  change D.d⁻¹ * D.project (E.map (D.d*(D.d⁻¹*E.project z))) = D.relative z
  rw [mul_inv_cancel_left₀ D.nz,E.right (subset_closure inside)]
  rfl

theorem lower (ω : Config) (low : 40*mesh ε ≤ d) (safe : T.secure d ω)
    {j : ℕ} (hj : T.hit ω d ≤ j) (early : clock P ω j < log (radius U)/2) :
    ChartPlan.back P ω 0 j '' ball 0 (1-3*d^(1/2:ℝ)) ⊆ T.actual ω := by
  let i := T.hit ω d
  let D := P.charts P.first
  have sh := safe.resolve_left ((clock_mono P ω hj).trans_lt early).not_ge
  rw [T.preserved ω d low le_rfl] at sh
  rintro _ ⟨z,hz,rfl⟩
  have lim : 1-3*d^(1/2:ℝ) ≤ 1 :=
    sub_le_self _ (mul_nonneg (by norm_num) (rpow_nonneg
      ((by unfold mesh;positivity : 0 ≤ 40*mesh ε).trans low) _))
  have small := mem_ball_zero_iff.mp hz
  have one := small.trans_le lim
  let w := ChartPlan.back P ω i j z
  have norm : ‖w‖ ≤ ‖z‖ := frame_contract (ChartPlan.chart P ω i) (ChartPlan.chart P ω j)
    D.unit one (nested P ω hj)
  refine ⟨(ChartPlan.chart P ω i).map (D.d*w),sh ⟨D.d*w,?_,rfl⟩,?_⟩
  · rw [mem_ball_zero_iff,norm_mul,D.unit,one_mul]
    exact norm.trans_lt small
  exact frame_link D (ChartPlan.chart P ω i) (ChartPlan.chart P ω j) D.unit one (nested P ω hj)

theorem price (dom : Domain U) (ep : 0 < ε) (low : ε ≤ d) (high : d ≤ 1/10000)
    (small : 3*d^(1/2:ℝ) < 1) :
    ∃ F : Set Config, MeasurableSet F ∧ (crit).real F ≤ ringBudget p*d^(ringExponent p) ∧
      ∀ ω ∉ F, T.secure d ω := by
  choose F mf sub budget ok using T.one_shield d dom ep low high small
  refine ⟨⋃ i, F i,MeasurableSet.iUnion mf,?_,?_⟩
  · have disj : Pairwise (Function.onFun Disjoint F) :=
      fun i j ne => Disjoint.mono (sub i) (sub j) (T.disjoint_cells d ne)
    rw [measureReal_iUnion_fintype disj mf]
    refine (Finset.sum_le_sum (fun i _ => budget i)).trans ?_
    rw [← Finset.sum_mul,← measureReal_iUnion_fintype (μ:=crit) (T.disjoint_cells d)
      (T.cell_measurable d dom.1),cell_union,probReal_univ,one_mul]
  intro ω good
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show ω ∈ ⋃ i, T.cell d i by rw [cell_union];trivial)
  exact ok i ω hi (fun bad => good (mem_iUnion.mpr ⟨_,bad⟩))

#print axioms price
#print axioms lower

end TrackArc

end Shadow

end
end KiwiLean.R404.Triangular.Drive

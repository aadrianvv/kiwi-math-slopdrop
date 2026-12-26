import KiwiLean.R404.DriveArcCell
import KiwiLean.R404.DriveArcProtect

/-! Protection against the unused part of the auxiliary white arc.
The charge is paid at its own stopping stage, without any union bound
over the possible stopping times. -/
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

def secure (ω : Config) :=
  log (radius U)/2 ≤ clock P ω (T.hit ω d) ∨
    (chart P ω (T.hit ω d)).map '' ball 0 (1-3*d^(1/2:ℝ)) ⊆
      tileRegion ((T.mark (P.stage (T.hit ω d) ω)).body ω)

theorem one_shield (dom : Domain U) (ep : 0 < ε) (low : ε ≤ d) (high : d ≤ 1/10000)
    (small : 3*d^(1/2:ℝ) < 1) (i : Idx) :
    ∃ F : Set Config, MeasurableSet F ∧ F ⊆ T.cell d i ∧
      (crit).real F ≤ (crit).real (T.cell d i) * (ringBudget p*d^(ringExponent p)) ∧
      ∀ ω ∈ T.cell d i, ω ∉ F → T.secure d ω := by
  let j := P.decode i.2
  have eq (ω : Config) (mem : ω ∈ T.cell d i) : P.stage (T.hit ω d) ω = j := by
    rw [mem.1,mem.2]
  have dp := ep.trans_le low
  by_cases ne : ∃ ω ∈ T.cell d i, clock P ω (T.hit ω d) < log (radius U)/2
  · obtain ⟨ω,mem,early⟩ := ne
    have short := T.small_at_hit ω d dom low early
    unfold clock time at early
    rw [eq ω mem] at short early
    have cost := T.cost j early d low high short
    let V := (P.view j).sites
    let W := (T.mark j).white
    let f := (P.charts j).toDiskMap.chart
    let G := f.image (1-3*d^(1/2:ℝ))
    have fin := (P.domains j).1
    have me := T.cell_measurable d dom.1 i
    refine ⟨T.cell d i ∩ breach G V W,me.inter (measurable_breach _ fin _),
      inter_subset_left,?_,?_⟩
    · rw [fresh_breach_prob fin me (T.cell_fresh d i)]
      exact mul_le_mul_of_nonneg_left cost measureReal_nonneg
    intro ν hn good
    have rs : 1-3*d^(1/2:ℝ) ≤ 1 :=
      sub_le_self _ (mul_nonneg (by norm_num) (rpow_nonneg dp.le _))
    apply Or.inr
    rw [ChartPlan.chart,eq ν hn]
    exact protect (P.domains j) (T.mark j).paint.separate (f.connected rs)
      (f.origin (sub_pos.mpr small)) (f.inside rs) (fun bad => good ⟨hn,bad⟩)
  refine ⟨∅,MeasurableSet.empty,empty_subset _,?_,fun ω mem _ =>
    Or.inl (le_of_not_gt fun h => ne ⟨ω,mem,h⟩)⟩
  rw [measureReal_empty]
  exact mul_nonneg measureReal_nonneg
    (mul_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 6) (le_max_left _ _)) (rpow_nonneg dp.le _))

#print axioms one_shield

end TrackArc

end Shadow

end
end KiwiLean.R404.Triangular.Drive

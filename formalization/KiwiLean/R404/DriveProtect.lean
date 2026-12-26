import KiwiLean.R404.DriveImage
import KiwiLean.R404.DriveStep

/-! On each terminal history either the exploration ran to its long
cutoff or the surviving domain chart protects its entire inner disk
from the unseen continuation, outside a small conditional failure set. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
local notation "crit" => siteLaw critical

namespace ChartPlan
variable {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b)

def shielded (ω : Config) :=
  log (radius U)/2 ≤ clock P ω U.ncard ∨
    (chart P ω U.ncard).map '' ball 0 (1-3*ε^(1/2:ℝ)) ⊆ tileRegion (core U ω)

theorem one_shield (dom : Domain U) (ep : 0 ≤ ε) (small : 3*ε^(1/2:ℝ) < 1)
    (mp : 0 ≤ M) (i : Fin P.width) :
    ∃ F : Set Config, MeasurableSet F ∧ F ⊆ branch P.trace i ∧
      (crit).real F ≤ (crit).real (branch P.trace i) * (M*ε^b) ∧
      ∀ ω ∈ branch P.trace i, ω ∉ F → shielded P ω := by
  let j := P.decode i
  have eq (ω : Config) (mem : ω ∈ branch P.trace i) : P.stage U.ncard ω = j :=
    (P.toPlan.label_iff le_rfl ω i).mp mem
  have tr : (crit).real ∅ ≤ (crit).real (branch P.trace i) * (M*ε^b) := by
    rw [measureReal_empty]
    exact mul_nonneg measureReal_nonneg (mul_nonneg mp (rpow_nonneg ep _))
  by_cases ne : (branch P.trace i).Nonempty
  · obtain ⟨ω,mem⟩ := ne
    have cut := P.toPlan.cut dom.1 ω
    rw [eq ω mem] at cut
    rcases cut with long|⟨_,f,price⟩
    · refine ⟨∅,MeasurableSet.empty,empty_subset _,tr,fun ν hn _ => Or.inl ?_⟩
      rw [clock,time,eq ν hn]
      exact long
    let V := (P.view j).sites
    let W := (P.view j).white
    let G := f.image (1-3*ε^(1/2:ℝ))
    have fin := (P.domains j).1
    have me := Peel.branch_measurable P.trace dom.1 i
    refine ⟨branch P.trace i ∩ breach G V W,me.inter (measurable_breach _ fin _),
      inter_subset_left,?_,?_⟩
    · rw [fresh_breach_prob fin me (P.toPlan.fresh_label le_rfl i)]
      exact mul_le_mul_of_nonneg_left price measureReal_nonneg
    intro ν hn good
    have valid := P.toPlan.valid dom U.ncard ν
    rw [eq ν hn] at valid
    have rs : 1-3*ε^(1/2:ℝ) ≤ 1 :=
      sub_le_self _ (mul_nonneg (by norm_num) (rpow_nonneg ep _))
    apply Or.inr
    rw [chart,eq ν hn]
    exact (chart_image _ f rs).trans
      (valid.protected_set dom.1 (P.sound j).zero (f.connected rs)
        (f.origin (sub_pos.mpr small)) (f.inside rs) (fun bad => good ⟨hn,bad⟩))
  exact ⟨∅,MeasurableSet.empty,empty_subset _,tr,fun ω mem => (ne ⟨ω,mem⟩).elim⟩

end ChartPlan
#print axioms ChartPlan.one_shield

end
end KiwiLean.R404.Triangular.Drive

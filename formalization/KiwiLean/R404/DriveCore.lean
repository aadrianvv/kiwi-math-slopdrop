import KiwiLean.R404.DriveProtect

/-! The actual component left after deleting the open frontier is
sandwiched between the chart image and its concentric exhaustion,
with an explicit failure bound at all bounded clocks. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
local notation "crit" => siteLaw critical

namespace ChartPlan
variable {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b)

def actualCore (ω : Config) :=
  (P.charts P.first).relative '' tileRegion (core U ω)

theorem upper (dom : Domain U) (ω : Config) :
    actualCore P ω ⊆ back P ω 0 U.ncard '' ball 0 1 := by
  let D := P.charts P.first
  let E := chart P ω U.ncard
  rintro _ ⟨z,hz,rfl⟩
  have inside := tileRegion_mono (P.toPlan.valid dom U.ncard ω).remains hz
  have inv : ‖D.d⁻¹‖ = 1 := by rw [norm_inv,D.unit,inv_one]
  refine ⟨D.d⁻¹*E.project z,rotate_in inv (mem_ball_zero_iff.mp (E.onto inside)),?_⟩
  change D.d⁻¹ * D.project (E.map (D.d*(D.d⁻¹*E.project z))) = D.relative z
  rw [mul_inv_cancel_left₀ D.nz,E.right (subset_closure inside)]
  rfl

theorem lower (ω : Config) (short : shielded P ω)
    (early : clock P ω U.ncard < log (radius U)/2) :
    back P ω 0 U.ncard '' ball 0 (1-3*ε^(1/2:ℝ)) ⊆ actualCore P ω := by
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨(chart P ω U.ncard).map ((P.charts P.first).d*z),
    (short.resolve_left early.not_ge) ?_,rfl⟩
  exact ⟨(P.charts P.first).d*z,by
    simpa only [mem_ball,dist_zero_right,norm_mul,(P.charts P.first).unit,one_mul] using hz,rfl⟩

theorem price (dom : Domain U) (ep : 0 ≤ ε) (small : 3*ε^(1/2:ℝ) < 1)
    (mp : 0 ≤ M) :
    ∃ F : Set Config, MeasurableSet F ∧ (crit).real F ≤ M*ε^b ∧
      ∀ ω ∉ F, clock P ω U.ncard < log (radius U)/2 →
        back P ω 0 U.ncard '' ball 0 (1-3*ε^(1/2:ℝ)) ⊆ actualCore P ω ∧
        actualCore P ω ⊆ back P ω 0 U.ncard '' ball 0 1 := by
  choose F mf sub budget ok using one_shield P dom ep small mp
  refine ⟨⋃ i, F i,MeasurableSet.iUnion mf,?_,?_⟩
  · have disj : Pairwise (Function.onFun Disjoint F) :=
      fun i j ne => Disjoint.mono (sub i) (sub j) (branch_pairwise P.trace ne)
    rw [measureReal_iUnion_fintype disj mf]
    refine (Finset.sum_le_sum (fun i _ => budget i)).trans ?_
    rw [← Finset.sum_mul]
    change (∑ i : Fin P.trace.width, (crit).real (branch P.trace i)) * (M*ε^b) ≤ M*ε^b
    rw [← measureReal_iUnion_fintype (μ:=crit) (branch_pairwise P.trace)
      (Peel.branch_measurable P.trace dom.1),branch_union,probReal_univ,one_mul]
  intro ω good early
  have safe := ok (P.trace.label P.trace.height ω) ω rfl
    (fun bad => good (mem_iUnion.mpr ⟨_,bad⟩))
  exact ⟨lower P ω safe early,upper P dom ω⟩

end ChartPlan
#print axioms ChartPlan.price

end
end KiwiLean.R404.Triangular.Drive

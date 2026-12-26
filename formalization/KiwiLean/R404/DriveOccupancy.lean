import KiwiLean.R404.DriveWatch

/-! A pathwise version of the inverse-angle occupation sum,
with the exact expectation of the trace estimate. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical

variable {U : Set Site}

def visitCost (ε : ℝ) (B : Block) : ℝ :=
  if B.Active then mesh ε ^ 2 / max B.start.angle (mesh ε) else 0

def visits (T : Trace U) (ε : ℝ) (ω : Config) : ℝ :=
  ∑ j : Fin T.height, visitCost ε (T.block (j,T.label j ω))

theorem visitCost_nonneg {ε : ℝ} (ep : 0 < ε) (B : Block) : 0 ≤ visitCost ε B := by
  have up := mesh_pos ep
  unfold visitCost
  split <;> positivity

theorem visits_nonneg (T : Trace U) {ε : ℝ} (ep : 0 < ε) (ω : Config) :
    0 ≤ visits T ε ω :=
  Finset.sum_nonneg fun _ _ => visitCost_nonneg ep _

theorem visits_local (T : Trace U) (ε : ℝ) : Reads U (visits T ε) := by
  intro ω ν he
  unfold visits
  exact Finset.sum_congr rfl fun j _ => by rw [T.locality j ω ν he]

theorem visits_mean (T : Trace U) (fin : U.Finite) (ε : ℝ) :
    (∫ ω, visits T ε ω ∂crit) = ∑ i : T.Index, (T.block i).occupation ε := by
  let f (i : T.Index) := (T.block i).cell.indicator (fun _ => visitCost ε (T.block i))
  have ok (i) : Integrable (f i) crit := (integrable_const _).indicator (T.cell_measurable fin i)
  have eq (ω : Config) : visits T ε ω = ∑ i : T.Index, f i ω := by
    rw [Fintype.sum_prod_type,visits]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single (T.label j ω)]
    · exact (indicator_of_mem (show ω ∈ (T.block (j,T.label j ω)).cell from rfl)
        (fun _ => visitCost ε (T.block (j,T.label j ω)))).symm
    · intro i _ ne
      exact indicator_of_notMem (show ω ∉ (T.block (j,i)).cell from Ne.symm ne) _
    · simp
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => ok i)]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [integral_indicator (T.cell_measurable fin i),setIntegral_const,smul_eq_mul,
    Block.occupation,Block.work,visitCost,Block.mass]
  split <;> simp [mul_div_assoc]

#print axioms visits_mean

end
end KiwiLean.R404.Triangular.Drive

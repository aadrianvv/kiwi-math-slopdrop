import KiwiLean.R404.DriveWatch

/-! A test function of a physical transition has a smaller
unnormalized mean in modulus on any restriction by the past. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical

variable {U : Set Site} {ε K A M b : ℝ} (P : Plan U ε K A M b)

theorem restricted_cell (fin : U.Finite) (i : P.trace.Index) {E : Set Config}
    (h : Past P i.1 E) (g : State → ℂ) :
    ‖∫ ω in (P.trace.block i).cell ∩ E,
      g (P.trace.atTime (i.1.val+1) ω) - g (P.trace.state i.1 i.2) ∂crit‖ ≤
      ‖(P.trace.block i).delta g‖ := by
  let f := fun ω => g (P.trace.atTime (i.1.val+1) ω) - g (P.trace.state i.1 i.2)
  let a := P.decode i.2
  let t := fun ω => g (P.view ((P.rule a).dest ω)).state - g (P.trace.state i.1 i.2)
  have read : Reads (P.view a).sites t := by
    intro ω ν he
    simp only [t,(P.rule a).untouched ω ν fun x hx _ => he x hx]
  have ok : Integrable t crit := by
    by_cases small : (P.view a).sites.Finite
    · exact read.integrable small
    unfold t
    cases P.rule a with
    | halt => simp only [Decision.dest]; exact integrable_const _
    | go _ r => exact (small (fe r)).elim
  have hj : i.1.val < U.ncard := i.1.isLt
  have eq : EqOn f t (P.trace.block i).cell := by
    intro ω mem
    unfold f t a
    rw [P.time hj,P.step,(P.label_iff hj.le ω i.2).mp mem]
  have mg := P.trace.cell_measurable fin i
  have me := mg.inter (past_measurable P fin h)
  change ‖∫ ω in (P.trace.block i).cell ∩ E, f ω ∂crit‖ ≤
    ‖∫ ω in (P.trace.block i).cell, f ω ∂crit‖
  rw [setIntegral_congr_fun me (eq.mono inter_subset_left),setIntegral_congr_fun mg eq]
  exact fresh_le inter_subset_left me mg (past_fresh P i h) (P.fresh_label hj.le i.2) read ok

theorem restricted_step (fin : U.Finite) (j : Fin P.trace.height) {E : Set Config}
    (h : Past P j E) (g : State → ℂ) :
    ‖∫ ω in E, g (P.trace.atTime (j.val+1) ω) - g (P.trace.atTime j ω) ∂crit‖ ≤
      ∑ i : Fin P.trace.width, ‖(P.trace.block (j,i)).delta g‖ := by
  let f (i : Fin P.trace.width) := ((P.trace.block (j,i)).cell ∩ E).indicator
    (fun ω => g (P.trace.atTime (j.val+1) ω) - g (P.trace.state j i))
  have me := past_measurable P fin h
  have misc := fun i => (P.trace.cell_measurable fin (j,i)).inter me
  have ok (i) : Integrable (f i) crit :=
    ((P.trace.integrable fin g _).sub (integrable_const _)).indicator (misc i)
  have single (ω : Config) : ∑ i, f i ω = E.indicator
      (fun ν => g (P.trace.atTime (j.val+1) ν) - g (P.trace.atTime j ν)) ω := by
    rw [Finset.sum_eq_single (P.trace.label j ω)]
    · have mem : ω ∈ (P.trace.block (j,P.trace.label j ω)).cell := rfl
      by_cases e : ω ∈ E
      · rw [indicator_of_mem e]
        exact indicator_of_mem (mem_inter mem e) _
      exact (indicator_of_notMem (fun a => e a.2) _).trans (indicator_of_notMem e _).symm
    · intro i _ ne
      exact indicator_of_notMem (fun a => ne a.1.symm) _
    · simp
  rw [← integral_indicator me]
  simp_rw [← single]
  rw [integral_finsetSum _ (fun i _ => ok i)]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  unfold f
  rw [integral_indicator (misc i)]
  exact restricted_cell P fin (j,i) h g

#print axioms restricted_step

end
end KiwiLean.R404.Triangular.Drive

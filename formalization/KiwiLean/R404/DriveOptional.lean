import KiwiLean.R404.DriveRestricted

/-! A bounded stopping time can be used to start the telescoping
signal estimate without any extra factor for the number of stages. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Transform.Radial
local notation "crit" => siteLaw critical

variable {U : Set Site} {ε K A M b : ℝ} (P : Plan U ε K A M b)

structure AdaptedStop (t : Config → ℕ) : Prop where
  bound : ∀ ω, t ω ≤ P.trace.height
  past : ∀ j : Fin P.trace.height, Past P j {ω | t ω ≤ j.val}

theorem optional_sum (fin : U.Finite) {t : Config → ℕ} (ht : AdaptedStop P t)
    (g : State → ℂ) :
    ‖∫ ω, g (P.trace.terminal ω) - g (P.trace.atTime (t ω) ω) ∂crit‖ ≤
      ∑ i : P.trace.Index, ‖(P.trace.block i).delta g‖ := by
  let f (j : ℕ) := {ω | t ω ≤ j}.indicator
    (fun ω => g (P.trace.atTime (j+1) ω) - g (P.trace.atTime j ω))
  have ok (j : Fin P.trace.height) : Integrable (f j) crit :=
    ((P.trace.integrable fin g _).sub (P.trace.integrable fin g _)).indicator
      (past_measurable P fin (ht.past j))
  have split (ω : Config) : g (P.trace.terminal ω) - g (P.trace.atTime (t ω) ω) =
      ∑ j : Fin P.trace.height, f j ω := by
    let a (j) := g (P.trace.atTime (max j (t ω)) ω)
    have eq (j : ℕ) : f j ω = a (j+1) - a j := by
      by_cases h : t ω ≤ j
      · simp [f,h,a,max_eq_left (Nat.le_succ_of_le h)]
      simp [f,h,a,max_eq_right (le_of_not_ge h),max_eq_right (show j+1 ≤ t ω by omega)]
    rw [Fin.sum_univ_eq_sum_range (fun j => f j ω) P.trace.height]
    simp_rw [eq]
    rw [Finset.sum_range_sub]
    simp [a,max_eq_left (ht.bound ω),Trace.terminal]
  simp_rw [split]
  rw [integral_finsetSum _ (fun j _ => ok j),Fintype.sum_prod_type]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  unfold f
  rw [integral_indicator (past_measurable P fin (ht.past j))]
  exact restricted_step P fin j (ht.past j) g

theorem optional_signal (fin : U.Finite) {t : Config → ℕ} (ht : AdaptedStop P t)
    {C : ℝ} (h : Controlled P.trace ε b C) (rp : 1 ≤ radius U)
    (ep : 0 < ε) (small : ε ≤ 1) (cp : 0 < C) :
    ‖∫ ω, signal 1 (P.trace.terminal ω) - signal 1 (P.trace.atTime (t ω) ω) ∂crit‖ ≤
      size 1 ^ 4 * (2*C^2*budget U*ε^6) := by
  apply (optional_sum P fin ht (signal 1)).trans
  apply (Finset.sum_le_sum (fun i _ => h.drift i 1 rfl)).trans
  rw [← Finset.mul_sum]
  have e := mul_le_mul_of_nonneg_left (h.price_bound rp ep small cp)
    (by positivity : 0 ≤ C * size 1 ^ 4)
  linarith only [e]

#print axioms optional_signal

end
end KiwiLean.R404.Triangular.Drive

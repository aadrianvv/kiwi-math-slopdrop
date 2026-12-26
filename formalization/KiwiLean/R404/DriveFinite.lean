import KiwiLean.R404.DriveDomain
import KiwiLean.R404.DriveIncrements

/-! Finite-dimensional variance-six driving law for physical plans, with
independent Gaussian continuation when the exploration stops early.
No shape or regularity hypotheses on the sequence of domains are used. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

theorem finite_dimensional :
    ∃ q b K A M R : ℝ, 0 < q ∧ 0 < b ∧ 0 ≤ A ∧ 6 ≤ M ∧
    ∀ U : ℕ → Set Site, ∀ dom : ∀ n, Domain (U n), (∀ n, R ≤ radius (U n)) →
    Tendsto (fun n => radius (U n)) atTop atTop →
    ∃ P : ∀ n, Plan (U n) (radius (U n) ^ (-q)) K A M b,
    ∀ {ι : Type} [Fintype ι] (T : ℝ) (s t : ι → ℝ),
      (∀ i j x, x ∈ Ico (s i) (t i) → x ∈ Ico (s j) (t j) → i = j) →
      (∀ i, s i ≤ t i) →
      Tendsto (increments P (fun n => (dom n).1) T s t) atTop
        (𝓝 (independent (fun i => t i - s i))) := by
  obtain ⟨q,b,K,A,M,R,qp,bp,ap,mp,ok⟩ := physical
  refine ⟨q,b,K,A,M,R,qp,bp,ap,mp,?_⟩
  intro U dom big large
  obtain ⟨P,_⟩ := ok U dom big large
  have ep (n : ℕ) : 0 < radius (U n)^(-q) := by
    have pos := ((P n).sound (P n).first).pos
    rw [(P n).sites] at pos
    positivity
  have tiny : Tendsto (fun n => mesh (radius (U n)^(-q))) atTop (𝓝 0) := by
    simpa [mesh,Function.comp_def] using ((tendsto_rpow_neg_atTop qp).comp large).pow 10
  exact ⟨P,fun {_} _ => increments_limit P (fun n => (dom n).1) ap ep tiny⟩

#print axioms finite_dimensional

end
end KiwiLean.R404.Triangular.Drive

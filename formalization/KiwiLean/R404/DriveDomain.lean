import KiwiLean.R404.DriveWeak
import KiwiLean.R404.DriveActual

/-! On any sequence of hole-free domains with radius tending to infinity,
there exist actual fresh binary exploration plans with the variance-six
limit for all bounded predictable signals after independent continuation. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

theorem physical :
    ∃ q b K A M R : ℝ, 0 < q ∧ 0 < b ∧ 0 ≤ A ∧ 6 ≤ M ∧
    ∀ U : ℕ → Set Site, ∀ dom : ∀ n, Domain (U n), (∀ n, R ≤ radius (U n)) →
    Tendsto (fun n => radius (U n)) atTop atTop →
    ∃ P : ∀ n, Plan (U n) (radius (U n) ^ (-q)) K A M b,
    ∀ T : ℝ, 0 ≤ T → ∀ f : ∀ n, ℕ → (P n).pos → ℝ, (∀ n j y, |f n j y| ≤ 1) →
      Tendsto (laws P (fun n => (dom n).1) T f) atTop (𝓝 (normal T)) := by
  obtain ⟨q,b,A,M,K,qp,bp,ap,mp,ok⟩ := plans
  obtain ⟨R,build⟩ := ok K le_rfl
  refine ⟨q,b,K,A,M,max 1 R,qp,bp,ap,mp,?_⟩
  intro U dom big large
  let P := fun n => Classical.choice (build _ (dom n) (le_trans (le_max_right _ _) (big n)))
  have ep (n : ℕ) : 0 < radius (U n)^(-q) := by
    have := zero_lt_one.trans_le ((le_max_left _ _).trans (big n))
    positivity
  have tiny : Tendsto (fun n => mesh (radius (U n)^(-q))) atTop (𝓝 0) := by
    simpa [mesh,Function.comp_def] using ((tendsto_rpow_neg_atTop qp).comp large).pow 10
  exact ⟨P,fun _ tp => weak P (fun n => (dom n).1) ap ep tiny tp⟩

#print axioms physical

end
end KiwiLean.R404.Triangular.Drive

import KiwiLean.R404.DriveModulus
import KiwiLean.R404.DriveDistribution

/-! The lattice exploration driver has a uniform modulus in probability
on compact horizons. Its increments, continued independently only after
the final physical domain clock, converge to Brownian increments at rate six. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical

theorem convergence :
    ∃ q b K A M R : ℝ, 0 < q ∧ 0 < b ∧ 0 ≤ A ∧ 6 ≤ M ∧
    ∀ U : ℕ → Set Site, (∀ n, Domain (U n)) → (∀ n, R ≤ radius (U n)) →
    Tendsto (fun n => radius (U n)) atTop atTop →
    ∃ P : ∀ n, Plan (U n) (radius (U n) ^ (-q)) K A M b,
    (∀ {ι : Type} [Fintype ι] (s t : ι → ℝ), (∀ i, 0 ≤ s i) → (∀ i, s i ≤ t i) →
      (∀ i j x, x ∈ Ico (s i) (t i) → x ∈ Ico (s j) (t j) → i = j) →
      TendstoInDistribution (fun n => continued (P n) s t) atTop id
        (fun _ => source ι) (independent (fun i => t i - s i))) ∧
    ∀ T : ℕ, ∀ h η : ℝ, 0 < h → 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (crit).real (bad (P n) T h δ) < η := by
  obtain ⟨q,b,K,A,M,R,qp,bp,ap,mp,ok⟩ := driving_law
  refine ⟨q,b,K,A,M,R,qp,bp,ap,mp,?_⟩
  intro U dom big large
  obtain ⟨P,inc,mod⟩ := ok U dom big large
  refine ⟨P,?_,mod⟩
  intro ι _ s t sp st sep
  obtain ⟨T,tt⟩ := (finite_range t).bddAbove
  have tiny : Tendsto (fun n => mesh (radius (U n)^(-q))) atTop (𝓝 0) := by
    simpa [mesh,Function.comp_def] using ((tendsto_rpow_neg_atTop qp).comp large).pow 10
  exact remove_padding P (fun n => (dom n).1) tiny sp st
    (fun i => tt (mem_range_self i)) (inc T s t sep st)

#print axioms convergence

end
end KiwiLean.R404.Triangular.Drive

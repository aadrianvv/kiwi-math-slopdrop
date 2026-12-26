import KiwiLean.R404.DriveLaw
import KiwiLean.R404.DriveUniform

/-! Simultaneous driving law and deterministic Loewner identification
for the same physical explorations. The final assertion is pathwise,
without any exceptional configurations or choice of coupling. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric ChartPlan
local notation "crit" => siteLaw critical

theorem charted :
    ∃ q p R : ℝ, 0 < q ∧ 0 < p ∧ p < 1 ∧
    ∀ U : ℕ → Set Site, (∀ n, Domain (U n)) → (∀ n, R ≤ radius (U n)) →
    Tendsto (fun n => radius (U n)) atTop atTop →
    ∃ P : ∀ n, ChartPlan (U n) (radius (U n) ^ (-q)) 36 3072 (ringBudget p) (ringExponent p),
    (∀ {ι : Type} [Fintype ι] (s t : ι → ℝ), (∀ i, 0 ≤ s i) → (∀ i, s i ≤ t i) →
      (∀ i j x, x ∈ Ico (s i) (t i) → x ∈ Ico (s j) (t j) → i = j) →
      TendstoInDistribution (fun n => continued (P n).toPlan s t) atTop id
        (fun _ => source ι) (independent (fun i => t i - s i))) ∧
    (∀ T : ℕ, ∀ h η : ℝ, 0 < h → 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (crit).real (bad (P n).toPlan T h δ) < η) ∧
    ∀ (ω : ℕ → Config) (k : ℕ → ℕ) {a : ℝ → ℝ} {T : ℝ}, Continuous a →
      Tendsto (fun n => clock (P n) (ω n) (k n)) atTop (𝓝 T) →
      (∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ j < k n,
        |a (clock (P n) (ω n) j) - ChartPlan.start (P n) (ω n) j| ≤ e) →
      (∀ n, k n ≤ (U n).ncard) → ∀ r : ℝ, r < 1 →
        TendstoUniformlyOn (fun n => back (P n) (ω n) 0 (k n)) (flow a T)
          atTop (closedBall 0 r) := by
  obtain ⟨q,p,R,qp,pp,lt,build⟩ := chart_power
  refine ⟨q,p,max 1 R,qp,pp,lt,?_⟩
  intro U dom big large
  let P := fun n => Classical.choice (build _ (dom n) ((le_max_right _ _).trans (big n)))
  let Q := fun n => (P n).toPlan
  have ep (n : ℕ) : 0 < radius (U n)^(-q) := by
    have := zero_lt_one.trans_le ((le_max_left _ _).trans (big n))
    positivity
  have tiny : Tendsto (fun n => mesh (radius (U n)^(-q))) atTop (𝓝 0) := by
    simpa [mesh,Function.comp_def] using ((tendsto_rpow_neg_atTop qp).comp large).pow 10
  have ap : (0:ℝ) ≤ 3072 := by norm_num
  have fin := fun n => (dom n).1
  refine ⟨P,?_,fun T _ _ hp ηp => modulus Q fin ap ep tiny T hp ηp,?_⟩
  · intro ι _ s t sp st sep
    obtain ⟨T,tt⟩ := (finite_range t).bddAbove
    exact remove_padding Q fin tiny sp st (fun i => tt (mem_range_self i))
      (increments_limit Q fin ap ep tiny T s t sep st)
  intro ω k a T ca target drivers hk r rs
  exact conformal_limit P ω k ca tiny target drivers hk rs

#print axioms charted

end
end KiwiLean.R404.Triangular.Drive

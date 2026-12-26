import KiwiLean.R404.DriveFinite
import KiwiLean.R404.DriveTight

/-! For large physical domains the very same plans have jointly Gaussian
increments after independent continuation and an equicontinuous-in-probability
stopped driver before continuation. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical

theorem modulus {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, Plan (U n) (ε n) K A M b) (fin : ∀ n, (U n).Finite)
    (ap : 0 ≤ A) (ep : ∀ n, 0 < ε n)
    (tiny : Tendsto (fun n => mesh (ε n)) atTop (𝓝 0))
    (T : ℕ) {h η : ℝ} (hp : 0 < h) (p : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (crit).real (bad (P n) T h δ) < η := by
  obtain ⟨k,kp,bound⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((grid_vanish T hp).eventually (gt_mem_nhds p))).exists
  refine ⟨width k,by unfold width; positivity,?_⟩
  have large : 1 ≤ (k:ℝ) := by exact_mod_cast kp
  filter_upwards [fine_eventually ap large ep tiny] with n fine
  exact (grid_bound (P n) (fin n) kp fine T h).trans_lt bound

theorem driving_law :
    ∃ q b K A M R : ℝ, 0 < q ∧ 0 < b ∧ 0 ≤ A ∧ 6 ≤ M ∧
    ∀ U : ℕ → Set Site, ∀ dom : ∀ n, Domain (U n), (∀ n, R ≤ radius (U n)) →
    Tendsto (fun n => radius (U n)) atTop atTop →
    ∃ P : ∀ n, Plan (U n) (radius (U n) ^ (-q)) K A M b,
    (∀ {ι : Type} [Fintype ι] (T : ℝ) (s t : ι → ℝ),
      (∀ i j x, x ∈ Ico (s i) (t i) → x ∈ Ico (s j) (t j) → i = j) →
      (∀ i, s i ≤ t i) →
      Tendsto (increments P (fun n => (dom n).1) T s t) atTop
        (𝓝 (independent (fun i => t i - s i)))) ∧
    ∀ T : ℕ, ∀ h η : ℝ, 0 < h → 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (crit).real (bad (P n) T h δ) < η := by
  obtain ⟨q,b,K,A,M,R,qp,bp,ap,mp,ok⟩ := finite_dimensional
  refine ⟨q,b,K,A,M,R,qp,bp,ap,mp,?_⟩
  intro U dom big large
  obtain ⟨P,inc⟩ := ok U dom big large
  have ep (n : ℕ) : 0 < radius (U n)^(-q) := by
    have pos := ((P n).sound (P n).first).pos
    rw [(P n).sites] at pos
    positivity
  have tiny : Tendsto (fun n => mesh (radius (U n)^(-q))) atTop (𝓝 0) := by
    simpa [mesh,Function.comp_def] using ((tendsto_rpow_neg_atTop qp).comp large).pow 10
  exact ⟨P,inc,fun T _ _ hp p => modulus P (fun n => (dom n).1) ap ep tiny T hp p⟩

#print axioms driving_law

end
end KiwiLean.R404.Triangular.Drive

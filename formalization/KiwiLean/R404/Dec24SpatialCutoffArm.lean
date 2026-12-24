import KiwiLean.R404.Dec24NolinOneWindow
import KiwiLean.R404.Dec24SpatialBiasBound

/-! The exact root arm bound required for every fixed spatial cutoff.
The factor (max 1 (2*K))/2 is the real Euclidean cutoff box scale. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory OrdinaryArms Clock
open scoped ENNReal Topology

theorem spatialCutoffArm_from_nolin {ε q g η c d : ℝ} (P : PublishedStrips ε q g η)
    (amp : PublishedLengthAmplification) (oneWord : PublishedOneWord) (hd : 0<d)
    (sharp4 : PowerOrder (fun R => Clock.weight (diskExit R)) c)
    (sharp1 : Tendsto (fun r : ℝ => r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d))
    {σ : Type*} {lam : ℝ} (paths : σ → NearCriticalSpatialPath lam) (K : ℝ) :
    ∃ B ≥ 0, ∀ j, ∀ᶠ R : ℝ in atTop, ∀ L : ℕ, 0<L →
      (L:ℝ) ≤ (max 1 (2*K)*R)/2 →
      (siteLaw ((paths j).p R)).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤
        B*(L:ℝ)^(-armExponent) := by
  let A := max 1 (2*K)
  have hA : 0<A := zero_lt_one.trans_le (le_max_left _ _)
  have hΛ : 0 < |lam| + 1 := by positivity
  obtain ⟨k,B,hk,hB,arm⟩ := common_colored_powers P amp oneWord hA hΛ hd sharp4 sharp1
  refine ⟨B,hB.le,?_⟩
  intro j
  filter_upwards [arm (paths j).p (paths j).smallBias,eventually_ge_atTop (0:ℝ)] with R h hR L hL hLK
  have H : (L:ℝ)≤A*R := hLK.trans (div_le_self (mul_nonneg hA.le hR) (by norm_num))
  rw [←origin_fullPlaneArm_eq_radius hL]
  exact (h L hL H).2
#print axioms spatialCutoffArm_from_nolin
end KiwiLean.R404.Triangular
end

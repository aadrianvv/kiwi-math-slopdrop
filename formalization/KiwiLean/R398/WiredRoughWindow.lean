import KiwiLean.R398.WiredWindowProbability
import KiwiLean.R398.WindowPower

/-! The rough reach bound follows from the same mesoscopic window and
the explicit local independent shield, not from an independent LSW
one-arm asymptotic. -/

namespace KiwiLean.R398.Arm

open Filter Real Set
open KiwiLean.R404.Triangular
open scoped Topology
noncomputable section

theorem rough_of_window_power {p q k γ β η : ℝ} (hrs : AttachmentRSW p) (hwide : WindowCrossRSW q)
    (hk : 0 < k) (hγ : 0 < γ) (hγ' : γ < 1) (hβ : 0 < β) (hη : 0 < η)
    (tests : MesoscopicPower Transform.window k γ β) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ R : ℝ in atTop, ∀ {U : Set Site}, Domain U →
      R/3 ≤ radius U → radius U ≤ 3*R →
      diskProb (50*meso γ R) ≤ K * condArm U (meso γ R) ∧
        radius U ^ armExponent * reachProb U (meso γ R) * R^(-η) ≤
          K * (meso γ R)^armExponent := by
  obtain ⟨Kt,hKt,ht⟩ := tests
  let m₀ := windowMassFloor p q
  let K₀ := 2*k/m₀
  let K := max 1 (max (1/p^3) K₀)
  have hM : 0 < m₀ := windowMassFloor_pos hrs.pos hwide.pos
  have K₁ : 1/p^3 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have K₂ : K₀ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hRpow : Tendsto (fun R : ℝ => Kt*R^(-β)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hβ).const_mul Kt
  have hℓlim : Tendsto (meso γ) atTop atTop := tendsto_rpow_atTop (sub_pos.mpr hγ')
  refine ⟨K,le_max_left _ _,?_⟩
  filter_upwards [ht,macroscopic_clearance,eventually_meso_clearance clearanceFraction_pos hγ,
    hℓlim.eventually (eventually_ge_atTop (200:ℝ)),eventually_ge_atTop (1:ℝ),
    hRpow.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))]
    with R ht hmac hclear hℓ hR herr U dom hradlo hradhi
  let ℓ := meso γ R
  have hℓ' : 1 ≤ ℓ := by linarith
  have hℓp : 0 < ℓ := by linarith
  have hRp : 0 < R := by linarith
  have hr : 0 < radius U := (div_pos hRp (by norm_num)).trans_le hradlo
  have hU : disk (1604*ℓ) ⊆ U :=
    (show disk (1604*ℓ) ⊆ disk (clearanceFraction*R) from fun _ hx =>
      (show euclideanRadius _ ≤ 1604*ℓ from hx).trans hclear).trans (hmac U dom hradlo hradhi)
  have ha := hrs.attach dom hℓ' hU
  refine ⟨ha.trans (mul_le_mul_of_nonneg_right K₁ (condArm_pos dom hℓ').le),?_⟩
  have hReach := reachProb_pos dom hℓ'
  have hCond := condSmooth_window_lower hrs hwide dom hℓ hU
  rw [condSmooth,le_div_iff₀ hReach] at hCond
  have hmass : testMass Transform.window U ℓ ≤ 2*k*ℓ^armExponent := by
    have hh := (abs_le.mp (ht U dom hradlo hradhi)).2
    have hh' : testMass Transform.window U ℓ/(k*ℓ^armExponent) ≤ 2 := by linarith
    have hm := (div_le_iff₀ (show 0 < k*ℓ^armExponent by positivity)).1 hh'
    linarith
  have hreachUpper : radius U ^ armExponent * reachProb U ℓ ≤ K₀ * ℓ^armExponent := by
    have hd := mul_le_mul_of_nonneg_left hCond (Real.rpow_nonneg hr.le armExponent)
    have he : K₀*ℓ^armExponent = (2*k*ℓ^armExponent)/m₀ := by unfold K₀; ring
    rw [he]
    apply (le_div_iff₀ hM).2
    unfold testMass at hmass
    linarith [show radius U ^ armExponent * (m₀*reachProb U ℓ)
      = radius U ^ armExponent * reachProb U ℓ * m₀ by ring]
  calc
    _ ≤ radius U ^ armExponent * reachProb U ℓ * 1 :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)) (by positivity)
    _ ≤ K₀ * ℓ^armExponent := by rwa [mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right K₂ (by positivity)

end
end KiwiLean.R398.Arm

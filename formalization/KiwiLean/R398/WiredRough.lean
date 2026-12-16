import KiwiLean.R398.WiredAttachment
import KiwiLean.R398.WiredPower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The rough upper bound in the wired comparison can be obtained from
the ordinary disk-arm exponent and the already established attachment.
No separate annular exponent or quasi-multiplicativity hypothesis is
needed. The macroscopic disk clearance remains explicit. -/

namespace KiwiLean.R398.Arm

open Filter MeasureTheory Real Set
open KiwiLean.R404.Triangular
open scoped Topology
noncomputable section

/-- The nonquantitative disk one-arm exponent of LSW, with no prefactor. -/
def DiskArmPower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop,
    r^(-(armExponent+ε)) ≤ diskProb r ∧ diskProb r ≤ r^(-armExponent+ε)

theorem diskArmPower_of_logLimit
    (h : Tendsto (fun r : ℝ => log (diskProb r)/log r) atTop (𝓝 (-armExponent))) :
    DiskArmPower := by
  intro ε hε
  have ha : 0 < armExponent := by norm_num [armExponent]
  filter_upwards [h.eventually (eventually_gt_nhds (by linarith : -armExponent-ε < -armExponent)),
    h.eventually (eventually_lt_nhds (by linarith : -armExponent < -armExponent+ε)),
    h.eventually (eventually_lt_nhds (by linarith : -armExponent < -armExponent/2)),
    eventually_gt_atTop (1:ℝ)] with r hlow hu hneg hr
  have hL : 0 < log r := Real.log_pos hr
  have hR : 0 < r := zero_lt_one.trans hr
  have hp : 0 < diskProb r := by
    have hh : 0 ≤ diskProb r := measureReal_nonneg
    by_contra hn
    have he : diskProb r = 0 := le_antisymm (le_of_not_gt hn) hh
    simp only [he,Real.log_zero,zero_div] at hneg
    linarith
  have hl := (lt_div_iff₀ hL).1 hlow
  have hhi := (div_lt_iff₀ hL).1 hu
  constructor
  · rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hR _) hp,Real.log_rpow hR]
    linarith
  · rw [← Real.log_le_log_iff hp (Real.rpow_pos_of_pos hR _),Real.log_rpow hR]
    exact hhi.le

theorem eventually_meso_clearance {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) :
    ∀ᶠ R : ℝ in atTop, 1604*meso γ R ≤ ρ*R := by
  have h : Tendsto (fun R : ℝ => 1604*R^(-γ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hγ).const_mul (1604:ℝ)
  filter_upwards [h.eventually (eventually_lt_nhds hρ),eventually_gt_atTop (0:ℝ)] with R hR hp
  rw [meso,sub_eq_add_neg,Real.rpow_add hp,Real.rpow_one]
  calc
    _ = (1604*R^(-γ))*R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hR.le hp.le

/-- The two rough inequalities needed by the wired comparison hold
uniformly on the mesoscopic scale, assuming ordinary RSW, the ordinary
one-arm exponent, and a fixed macroscopic disk contained in the domain.
No absolute prefactor or quantitative one-arm input is used. -/
theorem AttachmentRSW.rough_of_diskArmPower {p : ℝ} (hRSW : AttachmentRSW p)
    (power : DiskArmPower) {ρ γ η : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) (hγ' : γ < 1)
    (hη : 0 < η) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ R : ℝ in atTop, ∀ {U : Set Site}, Domain U →
      R/3 ≤ radius U → radius U ≤ 3*R → disk (ρ*R) ⊆ U →
      diskProb (50*meso γ R) ≤ K * condArm U (meso γ R) ∧
        radius U ^ armExponent * reachProb U (meso γ R) * R^(-η) ≤
          K * (meso γ R)^armExponent := by
  let ε := η/2
  let a := armExponent
  let K₀ := (1/p^3) * (3:ℝ)^a * (ρ/2)^(-a+ε) * (50:ℝ)^(a+ε)
  let K := max 1 (max (1/p^3) K₀)
  have he : 0 < ε := by dsimp [ε]; positivity
  have hp := hRSW.pos
  have ha : 0 < a := by norm_num [a,armExponent]
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have h₂ : 0 < ρ/2 := by positivity
  have hΓ : 0 < 1-γ := by linarith
  have limL : Tendsto (fun R : ℝ => 50*meso γ R) atTop atTop :=
    (tendsto_rpow_atTop hΓ).const_mul_atTop (by norm_num)
  have limR : Tendsto (fun R : ℝ => ρ/2*R) atTop atTop :=
    tendsto_id.const_mul_atTop h₂
  have K₁ : 1/p^3 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have K₂ : K₀ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,le_max_left _ _,?_⟩
  filter_upwards [eventually_meso_clearance hρ hγ,limL.eventually (power ε he),
    limR.eventually (power ε he),eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2/ρ)] with
    R hclear hlow hup hR hbig U dom hradlo hrad hcontains
  let L := meso γ R
  let M := (ρ/2)*R
  have hpR : 0 < R := zero_lt_one.trans_le hR
  have hpM : 0 < M := mul_pos h₂ hpR
  have hL : 1 ≤ L := Real.one_le_rpow hR hΓ.le
  have hpL : 0 < L := zero_lt_one.trans_le hL
  have hLR : L ≤ R := Real.rpow_le_self_of_one_le hR (by linarith)
  have hUm : 0 < radius U := (div_pos hpR (by norm_num)).trans_le hradlo
  have hSub : disk (1604*L) ⊆ U := by
    intro x hx
    apply hcontains
    exact (show euclideanRadius x ≤ 1604*L from hx).trans hclear
  have hArm : armProb U ≤ diskProb M := by
    apply measureReal_mono (boundary_subset_disk ?_)
    intro x hx
    apply hcontains
    have hM : 1 ≤ M := by
      have hh := (div_le_iff₀ hρ).1 hbig
      dsimp [M]
      linarith
    have h : euclideanRadius x ≤ M+1 := hx
    change euclideanRadius x ≤ ρ*R
    dsimp [M] at hM h
    linarith
  have hreach := reachProb_pos dom hL
  have hAt := hRSW.attach dom hL hSub
  refine ⟨hAt.trans (mul_le_mul_of_nonneg_right K₁ (condArm_pos dom hL).le),?_⟩
  change (50*L)^(-(a+ε)) ≤ diskProb (50*L) ∧ _ at hlow
  change _ ∧ diskProb M ≤ M^(-a+ε) at hup
  have hreachBound : reachProb U L ≤ (1/p^3)*M^(-a+ε) / (50*L)^(-(a+ε)) := by
    have hh := hAt
    rw [condArm,← mul_div_assoc] at hh
    have hh' := (le_div_iff₀ hreach).1 hh
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).2
    calc
      _ = (50*L)^(-(a+ε))*reachProb U L := by ring
      _ ≤ diskProb (50*L)*reachProb U L := mul_le_mul_of_nonneg_right hlow.1 hreach.le
      _ ≤ (1/p^3)*armProb U := hh'
      _ ≤ _ := mul_le_mul_of_nonneg_left (hArm.trans hup.2) (by positivity)
  have hscaled : radius U ^ a * reachProb U L * R^(-η) ≤
      (3*R)^a * ((1/p^3)*M^(-a+ε) / (50*L)^(-(a+ε))) * R^(-η) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (rpow_le_rpow hUm.le hrad ha.le) hreachBound
      hreach.le (by positivity)) (by positivity)
  have hnorm :
      (3*R)^a * ((1/p^3)*M^(-a+ε) / (50*L)^(-(a+ε))) * R^(-η) =
        K₀ * L^a * (L^ε*R^(-ε)) := by
    unfold M K₀
    rw [Real.mul_rpow (by norm_num) hpR.le,Real.mul_rpow h₂.le hpR.le,
      Real.rpow_neg (by positivity : 0 ≤ 50*L),div_inv_eq_mul,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 50) hpL.le,Real.rpow_add hpL]
    calc
      _ = ((1/p^3)*(3:ℝ)^a*(ρ/2)^(-a+ε)*(50:ℝ)^(a+ε))*L^a*
          (L^ε*((R^a*R^(-a+ε))*R^(-η))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hpR,← Real.rpow_add hpR]
        congr 3
        dsimp [ε]
        ring
  have hcross : L^ε*R^(-ε) ≤ 1 := by
    calc
      _ ≤ R^ε * R^(-ε) := mul_le_mul_of_nonneg_right
        (rpow_le_rpow hpL.le hLR he.le) (by positivity)
      _ = 1 := by rw [← Real.rpow_add hpR,add_neg_cancel,Real.rpow_zero]
  calc
    _ ≤ _ := hscaled
    _ = _ := hnorm
    _ ≤ K₀ * L^a := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hcross (by positivity : 0 ≤ K₀ * L^a)
    _ ≤ _ := mul_le_mul_of_nonneg_right K₂ (by positivity)

end
end KiwiLean.R398.Arm

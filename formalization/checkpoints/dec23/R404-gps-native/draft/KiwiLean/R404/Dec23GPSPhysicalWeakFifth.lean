import KiwiLean.R404.Dec23GPSMarkedWeakFifth
import KiwiLean.R404.Dec23GPSPhysicalDGLZCost
import KiwiLean.R404.Dec23GPSFrozenCenterCore

/-! The correct input is a rough variable-inner *ordinary* polychromatic
five-arm estimate. DGLZ Lemma 2.6(3) with exponent 3/2 is sufficient;
we do not assume a uniform sharp ratio with exponent 2. Actual center
4-arm normalization comes from the same fixed-inner law as the signed
wildcard bootstrap. -/
noncomputable section
open Real Set Function Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical Topology
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks PolyClip GPSScale

def UnmarkedWeakFive (D:ℝ→Set Site) (N:ℕ):Prop :=
  ∃W≥0,∀u v:ℝ,(N:ℝ)≤u→2*u≤v→PhysicalArm.weight D half 5 u v≤W*(u/v)^(3/2:ℝ)

theorem central_four_cost {D:ℝ→Set Site} {B:ℝ} {N:ℕ}
    (disks:PhysicalArm.DiskMasks D B) (P:UnmarkedMixedFour D N):
    ∃A≥0,∀h:ℕ,1≤h→(siteLaw half).real {w|physicalArms 0 h w}*(h:ℝ)^(5/4:ℝ)≤A:=by
  obtain ⟨C,c0,_,_,rooted,_⟩:=mixed_static_costs disks P
  let A:=max ((5:ℝ)^(5/4:ℝ)) (C*4^(5/4:ℝ))
  refine ⟨A, (Real.rpow_nonneg (by norm_num : (0:ℝ)≤5) _).trans (le_max_left _ _),?_⟩
  intro h hp
  have pos:0<(h:ℝ):=by exact_mod_cast (show 0<h by omega)
  by_cases sm:h≤5
  · have H:(h:ℝ)^(5/4:ℝ)≤(5:ℝ)^(5/4:ℝ):=Real.rpow_le_rpow pos.le (by exact_mod_cast sm) (by norm_num)
    exact (mul_le_of_le_one_left (Real.rpow_nonneg pos.le _) measureReal_le_one).trans (H.trans (le_max_left _ _))
  · have subset:{w:Config|physicalArms 0 h w}⊆staticEvent 4 h:=by
      intro w arm
      have W:=wildcard_crop (by decide : 0≤4) hp le_rfl ((frozen_center 0 h w).mpr arm)
      obtain ⟨σ,hit⟩:=static_mixed_bound (by decide) (by omega) W
      exact ⟨σ,by simpa only [show shiftConfig 0 w=w by funext z;simp [shiftConfig]] using hit⟩
    have H:=(measureReal_mono (μ:=siteLaw half) subset).trans (rooted h (by omega))
    rw [Real.div_rpow (by norm_num : (0:ℝ)≤4) pos.le] at H
    exact (mul_le_mul_of_nonneg_right H (Real.rpow_nonneg pos.le _)).trans (by
      rw [show C*(4^(5/4:ℝ)/(h:ℝ)^(5/4:ℝ))*(h:ℝ)^(5/4:ℝ)=C*4^(5/4:ℝ) by field_simp [(Real.rpow_pos_of_pos pos (5/4:ℝ)).ne']]
      exact le_max_right _ _)

theorem static_weak_five {D:ℝ→Set Site} {B:ℝ} {N:ℕ}
    (disks:PhysicalArm.DiskMasks D B) (start:1≤N) (P:UnmarkedWeakFive D N):
    ∃K≥0,∀s t:ℕ,1≤s→s+1<t→(siteLaw half).real (fiveZone s t)≤K*((s:ℝ)/(t:ℝ))^(3/2:ℝ):=by
  obtain ⟨W,w0,mac⟩:=P
  let k:=padding B;let L:=2*(4*(N:ℝ)*k)^2
  have k8:8≤k:=padding_ge_eight disks.error_nonneg
  refine ⟨max 1 W*L^(3/2:ℝ),by dsimp only [L];positivity,?_⟩
  intro s t sp gap
  have u:(N:ℝ)≤k*((2*N*s:ℕ):ℝ):=by
    push_cast
    have H:=mul_le_mul (show 1≤k by linarith only [k8]) (show (1:ℝ)≤s by exact_mod_cast sp) (by norm_num) (by linarith only [k8])
    have nn:0≤(N:ℝ):=by positivity
    nlinarith only [mul_le_mul_of_nonneg_left H nn,nn]
  exact clipped_disk_cost (j:=5) disks start (by norm_num) w0 sp (by omega) (fun v sep=>mac _ v u sep)

/-- No-fifth cost without any extra sharp variable-inner exponent, even
for physical small apertures; s=0 is not assigned a spurious five-arm
power. The actual queried inner shell is always r+1. -/
theorem no_extra_of_weak_disks {D:ℝ→Set Site} {B:ℝ} {N:ℕ}
    (disks:PhysicalArm.DiskMasks D B) (P:UnmarkedMixedFour D N) (F:UnmarkedWeakFive D N)
    (S:ℝ→Finset Site) (q:ℝ→Bias) {c A L:ℝ}
    (cp:0<c) (sites:∀ᶠ R in atTop,((S R).card:ℝ)≤A*R^2)
    (marks:∀ᶠ R in atTop,(q R).val*R^(3/4:ℝ)≤L):
    ∀δ>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ᶠ R in atTop,
      ((siteLaw half).prod (siteLaw (q R))).real (surgeryBad (S R) ⌊e*R⌋₊ ⌊c*R⌋₊)<δ:=by
  obtain ⟨_,_,four⟩:=central_four_cost disks P
  obtain ⟨_,nn,five⟩:=static_weak_five disks P.start F
  exact no_extra_channel_weak_limit S half q cp nn sites marks four five

#print axioms no_extra_of_weak_disks
end KiwiLean.R404.Triangular.GPSLocal

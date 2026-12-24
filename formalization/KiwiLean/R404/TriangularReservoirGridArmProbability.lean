import KiwiLean.R404.TriangularReservoirGridEvents
import KiwiLean.R404.TriangularArmCoreBounds

/-! Feed the smaller reservoirs from the literal one-arm inputs.
The core-count lower event is derived by the two-moment calculation,
not an additional uniform probability hypothesis. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Finset
open scoped ENNReal BigOperators

namespace KiwiLean.R404.Triangular

def reservoirCoreThreshold (k : ℝ) (t : ℕ) : ℕ :=
  ⌈ (coreFirstConstant k/2)*(t:ℝ)^volumeExponent ⌉₊

theorem reservoirCoreThreshold_lower (k : ℝ) (t : ℕ) :
    (coreFirstConstant k/2)*(t:ℝ)^volumeExponent ≤ (reservoirCoreThreshold k t:ℝ) :=
  Nat.le_ceil _

theorem reservoirCore_test_probability
    (p : Set.Icc (0 : ℝ) 1) (z : Site) {t : ℕ} (ht : 0 < t)
    {K k : ℝ} (hK : 0 ≤ K) (hk : 0 < k)
    (harmUpper : ∀ (x : Site) (L : ℕ), 0 < L → L ≤ 3*t →
      (siteLaw p).real (fullPlaneArm x L) ≤ K * (L : ℝ)^(-armExponent))
    (harmLower : ∀ x ∈ reservoirCore z t, k * ((3*t : ℕ) : ℝ)^(-armExponent) ≤
      (siteLaw p).real (fullPlaneArm x (3*t))) :
    (coreFirstConstant k)^2/(4*coreSecondConstant K) ≤
      (siteLaw p).real (SupportedColorTest.armCountTest (reservoirCore z t) (3*t)
        (reservoirCoreThreshold k t)).event := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have H := fullPlaneArmCount_lower_of_moments p (reservoirCore z t) (3*t)
    (coreFirstConstant_pos hk) (coreSecondConstant_pos K) (Real.rpow_pos_of_pos ht' _)
    (integral_reservoirCore_armCount_lower p z ht hk.le harmLower)
    (integral_reservoirCore_armCount_sq_upper p z ht hK harmUpper)
  convert H using 2
  ext ω
  change reservoirCoreThreshold k t ≤ fullPlaneArmCount (reservoirCore z t) (3*t) ω ↔ _
  exact Nat.ceil_le

theorem exists_required_small_box_number {k : ℝ} (hk : 0 < k) (B : ℝ) :
    ∃ m : ℕ, ∀ l ≥ 200*(m+1),
     let t := ⌊(l:ℝ)/(100*((m+1:ℕ):ℝ))⌋₊
     B*(l:ℝ)^volumeExponent ≤ ((((m+1)^2 * reservoirCoreThreshold k t):ℕ):ℝ) := by
  obtain ⟨m,hm,hM⟩ := exists_many_small_reservoir_scale (half_pos (coreFirstConstant_pos hk)) B
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine ⟨a,fun l hl => ?_⟩
  let t := ⌊(l:ℝ)/(100*((a+1:ℕ):ℝ))⌋₊
  change B*(l:ℝ)^volumeExponent ≤ ((((a+1)^2 * reservoirCoreThreshold k t):ℕ):ℝ)
  rw [Nat.cast_mul,Nat.cast_pow]
  refine (hM l hl).trans ?_
  rw [mul_comm (coreFirstConstant k/2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (reservoirCoreThreshold_lower k t) (by positivity)

#print axioms reservoirCore_test_probability
#print axioms exists_required_small_box_number

end KiwiLean.R404.Triangular

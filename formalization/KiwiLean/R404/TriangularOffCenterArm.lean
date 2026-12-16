import KiwiLean.R404.TriangularMicroscopicArm

/-! R404 (4): an observation disk may be centered off the marked lattice
site. After translating the source to zero the offset may vary with scale. -/

open Filter MeasureTheory Set Real
open scoped Topology
noncomputable section

namespace KiwiLean.R404.Triangular

open KiwiLean.R398.Arm

abbrev ArmPlane := EuclideanSpace ℝ (Fin 2)

def offCenterArm (z : ArmPlane) (r : ℝ) (ω : Config) : Prop :=
  ∃ x ∈ originCluster ω, r ≤ ‖equilateral x - z‖

theorem measurableSet_offCenterArm (z : ArmPlane) (r : ℝ) :
    MeasurableSet {ω | offCenterArm z r ω} := by
  have eq : {ω | offCenterArm z r ω} =
      ⋃ x : {x : Site // r ≤ ‖equilateral x - z‖}, {ω | x.val ∈ originCluster ω} := by
    ext ω
    simp [offCenterArm, and_comm]
  rw [eq]
  exact MeasurableSet.iUnion fun x ↦ measurableSet_mem_originCluster x

theorem offCenterArm_sandwich {z : ArmPlane} {d r : ℝ} (hz : ‖z‖ ≤ d) (ω : Config) :
    (EuclideanArm (r+d) ω → offCenterArm z r ω) ∧
      (offCenterArm z r ω → EuclideanArm (r-d) ω) := by
  constructor
  · rintro ⟨x,hx,hr⟩
    refine ⟨x,hx,?_⟩
    have e : equilateral x = (equilateral x - z) + z := by abel
    have t := norm_add_le (equilateral x - z) z
    rw [← e] at t
    change r+d ≤ ‖equilateral x‖ at hr
    linarith
  · rintro ⟨x,hx,hr⟩
    refine ⟨x,hx,?_⟩
    change r-d ≤ ‖equilateral x‖
    linarith [norm_sub_le (equilateral x) z]

def offCenterProb (p : Set.Icc (0 : ℝ) 1) (z : ArmPlane) (r : ℝ) : ℝ :=
  (siteLaw p).real {ω | offCenterArm z r ω}

theorem offCenterProb_sandwich {z : ArmPlane} {d r : ℝ} (hz : ‖z‖ ≤ d)
    (p : Set.Icc (0 : ℝ) 1) :
    euclideanArmProb p (r+d) ≤ offCenterProb p z r ∧
      offCenterProb p z r ≤ euclideanArmProb p (r-d) :=
  ⟨measureReal_mono (fun ω h ↦ (offCenterArm_sandwich hz ω).1 h),
   measureReal_mono (fun ω h ↦ (offCenterArm_sandwich hz ω).2 h)⟩

theorem diskPrefactor_offCenter {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (h : DiskPrefactor c η) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℝ in atTop, ∀ z : ArmPlane, ‖z‖ ≤ 2 →
      |r^armExponent * offCenterProb critical z r - c| ≤ K * r^(-(min η 1)) := by
  obtain ⟨K,hK,est⟩ := h
  refine ⟨2*K*(1/2:ℝ)^(-η)+4*c,by positivity,?_⟩
  have hrp : Tendsto (fun r : ℝ ↦ r+2) atTop atTop := tendsto_atTop_add_const_right atTop _ tendsto_id
  have hrm : Tendsto (fun r : ℝ ↦ r-2) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-2 : ℝ) tendsto_id
  filter_upwards [hrp.eventually est,hrm.eventually est,eventually_ge_atTop (4:ℝ)] with r hplus hminus hr z hz
  have a := shift_scale hr (show |r-(r+2)| ≤ 2 by rw [show r-(r+2) = -2 by ring]; norm_num) hK hc hη hplus
  have b := shift_scale hr (show |r-(r-2)| ≤ 2 by simp) hK hc hη hminus
  have nn : 0 ≤ r^armExponent := rpow_nonneg (by linarith) _
  obtain ⟨l,u⟩ := offCenterProb_sandwich (r := r) hz critical
  rw [criticalArmProb_eq] at l u
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp a).1, mul_le_mul_of_nonneg_left l nn],
    by linarith only [(abs_le.mp b).2, mul_le_mul_of_nonneg_left u nn]⟩

#print axioms diskPrefactor_offCenter

end KiwiLean.R404.Triangular

import KiwiLean.R404.Dec23RareCylinderStability
import KiwiLean.R404.Dec23CriticalMaxArm
import KiwiLean.R404.TriangularArmTranslation
import KiwiLean.R404.TriangularCylinderCalculus

/-! A sharp, uniformly translated one-arm comparison at *moving* parameters,
without a near-critical comparison premise. The spatial range is the full 3l
needed by the positive-record arguments. Only the Euclidean critical amplitude
is supplied; the optional audited R398 adapter removes this last premise. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory Filter Real
open KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem reads_arm_ball (z:Site) (r:ℕ) :
    EventReads (finite_boxAround z r).toFinset (fullPlaneArm z r) := by
  intro ω ν he
  apply propext
  change ω ∈ fullPlaneArm z r ↔ ν ∈ fullPlaneArm z r
  rw [fullPlaneArm_iff_localized,fullPlaneArm_iff_localized]
  have same : Set.EqOn ω ν (boxAround z r) := by simpa only [Set.Finite.coe_toFinset] using he
  have E : openSites ω ∩ boxAround z r=openSites ν ∩ boxAround z r := by
    ext x; constructor
    · rintro ⟨red,h⟩; exact ⟨(same h).symm.trans red,h⟩
    · rintro ⟨red,h⟩; exact ⟨(same h).trans red,h⟩
  rw [E]

def observationArea (l:ℕ) : ℕ := (12*(l+1))^2

theorem radius_area {r l:ℕ} (hr:r≤3*l) (z:Site) :
    (finite_boxAround z r).toFinset.card≤observationArea l := by
  rw [←Set.ncard_eq_toFinset_card _ (finite_boxAround z r),ncard_boxAround]
  exact Nat.pow_le_pow_left (by omega : 2*r+1≤12*(l+1)) _

theorem three_le_area (l:ℕ) : 3*l≤observationArea l := by
  unfold observationArea
  nlinarith only [Nat.zero_le (l*l)]

private theorem floor_le_arm {r N:ℕ} (hr:0<r) (room:r≤N) :
    (N:ℝ)^(-(1:ℝ))≤(r:ℝ)^(-armExponent) := by
  calc _ = (N:ℝ)⁻¹ := Real.rpow_neg_one _
       _ ≤ (r:ℝ)⁻¹ := inv_anti₀ (Nat.cast_pos.mpr hr) (by exact_mod_cast room)
       _ = (r:ℝ)^(-(1:ℝ)) := (Real.rpow_neg_one _).symm
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr : (1:ℝ)≤r)
         (by norm_num [armExponent])

/-- The window, the constants and the starting scale are independent of r, p and z.
Its parameter cost is proportional to l sqrt(log l), not merely to the number of sites. -/
theorem moving_radius_arms_from_disk {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ => r^armExponent*diskProb r) atTop (𝓝 c)) :
    ∃ e b K : ℝ, 0<e ∧ 0<b ∧ 0<K ∧ ∃ L:ℕ, ∀ l, L≤l →
      ∀ p : Icc (0:ℝ) 1, sizeObservationScale (observationArea l)*|2*(p:ℝ)-1|≤e →
      ∀ r:ℕ, 0<r → r≤3*l → ∀ z:Site,
        b*(r:ℝ)^(-armExponent)≤(siteLaw p).real (fullPlaneArm z r) ∧
        (siteLaw p).real (fullPlaneArm z r)≤K*(r:ℝ)^(-armExponent) := by
  obtain ⟨K,b,hK,hb,base⟩ := critical_box_arms_from_disk_limit hc lim
  obtain ⟨e,ep,h⟩ := stable_rare_cylinders (H:=1) hb (by norm_num)
  obtain ⟨L,step⟩ := eventually_atTop.mp h
  refine ⟨e,b/2,2*K,ep,by positivity,by positivity,L,?_⟩
  intro l hl p small r hr range z
  have N0 : L≤observationArea l := hl.trans ((by omega : l≤3*l).trans (three_le_area l))
  have C : b*(r:ℝ)^(-armExponent)≤(siteLaw critical).real (fullPlaneArm z r) ∧
      (siteLaw critical).real (fullPlaneArm z r)≤K*(r:ℝ)^(-armExponent) := by
    rw [fullPlaneArm_measureReal_eq_origin,origin_fullPlaneArm_eq_radius hr]
    exact base r hr
  have floor := (mul_le_mul_of_nonneg_left (floor_le_arm hr (range.trans (three_le_area l))) hb.le).trans C.1
  obtain ⟨lo,up⟩:=step _ N0 _ _ (reads_arm_ball z r) (radius_area range z) floor p small
  constructor <;> linarith only [lo,up,C.1,C.2]

#print axioms reads_arm_ball
#print axioms moving_radius_arms_from_disk
end KiwiLean.R404.Triangular.RecordCross
end

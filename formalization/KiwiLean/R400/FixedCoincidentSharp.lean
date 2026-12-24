import KiwiLean.R400.FixedPairRotation
import KiwiLean.R400.FixedOppositeRigidity
import KiwiLean.R400.FixedPseudoradiusReduction

/-!
# Discharge the coincident-pair hypothesis of the fixed-count reduction

Center at the double 1-point, then move along the ray through the
remaining mark by the exact antipodal radius. Both moves use the
actual analytic factor transport. Their composition followed by a
rotation gives a normalized pair; no covering hypothesis on the
candidate is required. Equality already forces antipodality in the
original coordinates, so a rotation alone recovers the extremizer.
-/

namespace KiwiLean.R400.FixedCoincidentSharp

open Complex Set Metric
open scoped ComplexConjugate
open FixedPairDiameter FixedPairRotation FixedOppositeCover FixedOppositeRemovableLift
open FixedCenteredFactorTransport FixedPseudohyperbolicCenter FixedCountAttainment
open FixedPseudoradiusReduction

noncomputable section

private theorem disk_mem {z : ℂ} (h : ‖z‖ < 1) : z ∈ unitDisk := by
  rwa [mem_ball, dist_zero_right]

theorem normalized_pair_of_coincident
    {f U V : ℂ → ℂ} {a b : ℂ} (data : UnitFactorData f a b b U V) :
    ∃ (r : ℝ) (g : ℂ → ℂ), Pair r g ∧ r ≤ markMax a b b ∧
      (r = markMax a b b → b = -a ∧ ‖a‖ = r) := by
  let M := markMax a b b
  have ha : ‖a‖ ≤ M := le_max_left _ _
  have hb : ‖b‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have m1 : M < 1 := max_lt data.markA (max_lt data.markB data.markC)
  have ne : a ≠ b := by
    intro eq
    have zero := data.factors.atZero a (disk_mem data.markA)
    have one := data.factors.atOne a (disk_mem data.markA)
    rw [sub_self, zero_mul] at zero
    rw [← eq, sub_self, zero_mul, zero_mul, zero] at one
    exact zero_ne_one (sub_eq_zero.mp one)
  obtain ⟨r, rp, rm, radius, sharp⟩ := exists_radius ha hb m1 ne
  have r1 := rm.trans_lt m1
  let t := diskMove b a
  have tn : t ≠ 0 := div_ne_zero (sub_ne_zero.mpr ne) (diskMove_denom data.markB data.markA)
  obtain ⟨u, unit, ray⟩ := unit_direction tn
  let k := u*(r:ℂ)
  have kn : ‖k‖ < 1 := by
    rw [show k = u*(r:ℂ) from rfl, norm_mul, unit, one_mul, norm_real, Real.norm_eq_abs, abs_of_pos rp]
    exact r1
  have centered : diskMove k (diskMove b a) = k := by
    have eq : diskMove b a = u*(opposedDistance r : ℂ) := by rw [radius]; exact ray.symm
    rw [eq]
    exact move_radius rp r1 unit
  have other : diskMove k (diskMove b b) = -k := by rw [diskMove_center]; simp [diskMove]
  have moved := unit_factor_data_centered (unit_factor_data_centered data data.markB) kn
  rw [centered, other] at moved
  refine ⟨r, _, rotated_opposite rp r1 unit moved.analytic moved.factors, rm, ?_⟩
  intro eq
  exact ⟨(sharp eq).1, (sharp eq).2.trans eq.symm⟩

/-- The previously external comparison premise now follows from the
actual covering property of the specified comparison pair. -/
theorem coincident_unit_lower {μ : ℝ} {h : ℂ → ℂ}
    (q : Pair μ h) (small : μ ≤ 1 / 39) (cover : IsCoveringMap q.restrict) :
    CoincidentUnitLower μ := by
  intro f U V a b data
  obtain ⟨_, _, p, bound, _⟩ := normalized_pair_of_coincident data
  exact (comparison_and_rigidity p q small cover).1.trans bound

/-- The original marks are already antipodal when their maximum modulus
is optimal. The resulting identity is on the full open disk. -/
theorem coincident_equality {μ : ℝ} {h : ℂ → ℂ}
    (q : Pair μ h) (small : μ ≤ 1 / 39) (cover : IsCoveringMap q.restrict)
    {f U V : ℂ → ℂ} {a b : ℂ} (data : UnitFactorData f a b b U V)
    (attains : markMax a b b = μ) :
    b = -a ∧ ‖a‖ = μ ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun z => 1-h (c*z)) unitDisk := by
  obtain ⟨r, g, p, bound, sharp⟩ := normalized_pair_of_coincident data
  have lower := (comparison_and_rigidity p q small cover).1
  have eq : r = markMax a b b := le_antisymm bound (attains.trans_le lower)
  obtain ⟨opposite, norm⟩ := sharp eq
  have na := norm.trans (eq.trans attains)
  have an := norm_pos_iff.mp (show 0 < ‖a‖ from q.positive.trans_eq na.symm)
  obtain ⟨u, unit, ray⟩ := unit_direction an
  rw [na] at ray
  have factors := data.factors
  rw [opposite, ← ray] at factors
  have rotated := rotated_opposite q.positive q.inside unit data.analytic factors
  have form := (comparison_and_rigidity rotated q small cover).2 rfl
  exact ⟨opposite, na, u⁻¹, by rw [norm_inv, unit, inv_one], undo_rotation unit form⟩

end
end KiwiLean.R400.FixedCoincidentSharp

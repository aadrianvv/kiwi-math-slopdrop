import KiwiLean.R400.FixedUnivalentMarkTrigger
import KiwiLean.R400.FixedStationarityFields
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# The genuine three-mark active alternative

A finite active weight vector is extended by zero to all three marks.
If it has two positive entries, its zero moment forces antipodality.
If it has three, every mark is a unit mark and the same positive
balanced weights appear in the geometric trigger. A singleton
cannot have zero moment. This closes the actual active alternative
independently of the Schiffer construction of feasible directions.
-/

namespace KiwiLean.R400.FixedThreeMarkSupport

open Complex
open scoped BigOperators
open FixedUnivalentMarkTrigger FixedStationarityFields
noncomputable section

private def extendedWeight {ι : Type*} (z : ι → ℂ)
    (w : {i : ι // ‖z i‖=1} → ℝ) (i : ι) : ℝ := by
  classical
  exact if h : ‖z i‖=1 then w ⟨i,h⟩ else 0

private theorem extension_mass {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (w : {i : ι // ‖z i‖=1} → ℝ) :
    ∑ i, extendedWeight z w i = ∑ i, w i := by
  classical
  have e := Fintype.sum_subtype_add_sum_subtype (fun i => ‖z i‖=1) (extendedWeight z w)
  have neg : ∑ i : {i : ι // ‖z i‖≠1}, extendedWeight z w i.1 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [extendedWeight,i.property]
  rw [neg, add_zero] at e
  rw [← e]
  apply Finset.sum_congr rfl
  intro i hi
  simp [extendedWeight,i.property]

private theorem extension_moment {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (w : {i : ι // ‖z i‖=1} → ℝ) :
    ∑ i, (extendedWeight z w i:ℂ)*z i = ∑ i, (w i:ℂ)*z i.1 := by
  classical
  have e := Fintype.sum_subtype_add_sum_subtype (fun i => ‖z i‖=1)
    (fun i => (extendedWeight z w i:ℂ)*z i)
  have neg : ∑ i : {i : ι // ‖z i‖≠1}, (extendedWeight z w i.1:ℂ)*z i.1 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [extendedWeight,i.property]
  rw [neg,add_zero] at e
  rw [← e]
  apply Finset.sum_congr rfl
  intro i hi
  simp [extendedWeight,i.property]

private theorem pair_opposite {a b : ℂ} (au : ‖a‖=1) (bu : ‖b‖=1)
    {aw bw : ℝ} (ap : 0<aw) (bp : 0<bw)
    (balance : (aw:ℂ)*a+(bw:ℂ)*b=0) : b = -a := by
  have e : (bw:ℂ)*b = -((aw:ℂ)*a) := by linear_combination balance
  have hn := congrArg norm e
  simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ap,
    abs_of_pos bp, au, bu, mul_one] at hn
  rw [hn] at e
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ap.ne')
  rw [mul_neg]
  exact e

private theorem single_ne_zero {z : ℂ} {w : ℝ} (p : 0<w) (unit : ‖z‖=1) :
    (w:ℂ)*z ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 p.ne') (norm_pos_iff.mp (by rw [unit]; norm_num))

/-- The exact antipodal-or-three-positive alternative for the original
a,b,c labels, with no geometric guess about the active subset. -/
theorem activeGeometry_of_three_weights {a b c : ℂ} {aw bw cw : ℝ}
    (an : 0≤aw) (bn : 0≤bw) (cn : 0≤cw)
    (au : 0<aw → ‖a‖=1) (bu : 0<bw → ‖b‖=1) (cu : 0<cw → ‖c‖=1)
    (mass : aw+bw+cw=1) (balance : (aw:ℂ)*a+(bw:ℂ)*b+(cw:ℂ)*c=0) :
    ActiveGeometry a b c := by
  by_cases ap : 0<aw
  · by_cases bp : 0<bw
    · by_cases cp : 0<cw
      · exact .threePositive (au ap) (bu bp) (cu cp) ap bp cp balance
      · have wc : cw=0 := le_antisymm (le_of_not_gt cp) cn
        have pair : (aw:ℂ)*a+(bw:ℂ)*b=0 := by simpa [wc] using balance
        exact .antipodalAB (au ap) (pair_opposite (au ap) (bu bp) ap bp pair)
    · have wb : bw=0 := le_antisymm (le_of_not_gt bp) bn
      by_cases cp : 0<cw
      · have pair : (aw:ℂ)*a+(cw:ℂ)*c=0 := by simpa [wb] using balance
        exact .antipodalAC (au ap) (pair_opposite (au ap) (cu cp) ap cp pair)
      · have wc : cw=0 := le_antisymm (le_of_not_gt cp) cn
        exact (single_ne_zero ap (au ap) (by simpa [wb,wc] using balance)).elim
  · have wa : aw=0 := le_antisymm (le_of_not_gt ap) an
    by_cases bp : 0<bw
    · by_cases cp : 0<cw
      · have pair : (bw:ℂ)*b+(cw:ℂ)*c=0 := by simpa [wa] using balance
        exact .antipodalBC (bu bp) (pair_opposite (bu bp) (cu cp) bp cp pair)
      · have wc : cw=0 := le_antisymm (le_of_not_gt cp) cn
        exact (single_ne_zero bp (bu bp) (by simpa [wa,wc] using balance)).elim
    · have wb : bw=0 := le_antisymm (le_of_not_gt bp) bn
      have cp : 0<cw := by linarith
      exact (single_ne_zero cp (cu cp) (by simpa [wa,wb] using balance)).elim

private theorem extension_nonnegative {ι : Type*} (z : ι → ℂ)
    (w : {i : ι // ‖z i‖=1} → ℝ) (hn : ∀ i, 0≤w i) (i : ι) :
    0≤extendedWeight z w i := by
  classical
  by_cases h : ‖z i‖=1
  · simpa [extendedWeight,h] using hn ⟨i,h⟩
  · simp [extendedWeight,h]

private theorem extension_positive_unit {ι : Type*} (z : ι → ℂ)
    (w : {i : ι // ‖z i‖=1} → ℝ) (i : ι) (p : 0<extendedWeight z w i) :
    ‖z i‖=1 := by
  by_contra! h
  have : extendedWeight z w i = 0 := by simp [extendedWeight,h]
  linarith

theorem activeGeometry_of_active_disk_moment (z : Fin 3 → ℂ)
    (w : {i : Fin 3 // ‖z i‖=1} → ℝ)
    (nonnegative : ∀ i, 0≤w i) (mass : ∑ i, w i=1)
    (moment : ∑ i, (w i:ℂ)*z i.1=0) :
    ActiveGeometry (z 0) (z 1) (z 2) := by
  have extMass := (extension_mass z w).trans mass
  have extMoment := (extension_moment z w).trans moment
  rw [Fin.sum_univ_three] at extMass extMoment
  exact activeGeometry_of_three_weights
    (extension_nonnegative z w nonnegative 0) (extension_nonnegative z w nonnegative 1)
    (extension_nonnegative z w nonnegative 2) (extension_positive_unit z w 0)
    (extension_positive_unit z w 1) (extension_positive_unit z w 2) extMass extMoment

theorem activeGeometry_of_disk_field_stationarity (z : Fin 3 → ℂ)
    (w : {i : Fin 3 // ‖z i‖=1} → ℝ)
    (nonnegative : ∀ i, 0≤w i) (mass : ∑ i, w i=1)
    {R : ℝ} (large : 1<R)
    (stationarity : ∀ coeff : ℂ, ∑ i : {i : Fin 3 // ‖z i‖=1},
      w i*(diskField R coeff (z i.1)/z i.1).re=0) :
    ActiveGeometry (z 0) (z 1) (z 2) :=
  activeGeometry_of_active_disk_moment z w nonnegative mass
    (disk_moment_of_stationarity (fun i : {i : Fin 3 // ‖z i‖=1} => z i.1)
      w (fun i => i.property) large stationarity)

end
end KiwiLean.R400.FixedThreeMarkSupport

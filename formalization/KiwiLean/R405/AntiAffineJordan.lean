import KiwiLean.R405.RotationJordan
import Mathlib.Analysis.Complex.Basic

/-! # A genuine anti-affine plane symmetry cannot fix a Jordan curve
Subtract any two distinct fixed points. Every further fixed point lies on their
real affine line, so a continuous real observable would separate antipodes. -/
namespace KiwiLean.R405
open Set Function Complex
open scoped ComplexConjugate

theorem anti_affine_not_fix_jordan {K : Circle → ℂ} (hK : Continuous K)
    (hi : Injective K) (a b : ℂ) : ¬∀ z, a*conj (K z)+b=K z := by
  intro fixed
  let d := K (-1) - K 1
  have hd : d≠0 := sub_ne_zero.mpr (fun he => Circle.neg_ne_self 1 (hi he))
  have hs (z : Circle) : a*conj (K z-K 1)=K z-K 1 := by
    rw [map_sub,mul_sub]
    linear_combination fixed z - fixed 1
  have hA : a≠0 := by
    rintro rfl
    exact hd (by simpa only [zero_mul,eq_comm] using hs (-1))
  let t (z : Circle) := (K z-K 1)/d
  have hr (z : Circle) : (t z).im=0 := by
    apply Complex.conj_eq_iff_im.mp
    change conj ((K z-K 1)/d)=(K z-K 1)/d
    rw [map_div₀]
    calc
      _ = (a*conj (K z-K 1))/(a*conj d) := (mul_div_mul_left _ _ hA).symm
      _ = _ := by rw [hs z,show a*conj d=d from hs (-1)]
  have ht : Continuous t := (hK.sub continuous_const).div_const _
  obtain ⟨z,hz⟩ := circle_antipodal_value (fun w => (t w).re) (continuous_re.comp ht)
  have he : t z=t (-z) := Complex.ext hz ((hr z).trans (hr (-z)).symm)
  exact Circle.neg_ne_self z (hi (sub_left_inj.mp ((div_left_inj' hd).mp he))).symm

#print axioms anti_affine_not_fix_jordan
end KiwiLean.R405

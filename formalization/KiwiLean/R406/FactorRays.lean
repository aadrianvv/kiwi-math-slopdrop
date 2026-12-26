import KiwiLean.R406.Phase
import KiwiLean.R406.FactorProduct

/-! The product has precisely the indicated zeros, with the rotated rays free of zeros. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace PositiveProduct
variable {g : ℂ → ℂ} {E : ℕ → ℝ} (P : PositiveProduct g E) (h : Pentagon g)
include P h

theorem root_iff (z : ℂ) : g z = 0 ↔ ∃ n, z = (E n:ℂ) := by
  constructor
  · intro gz
    by_contra! no
    have ne := tprod_one_add_ne_zero_of_summable (f := fun i => -(z / (E i:ℂ)))
      (fun i => by
        rw [←sub_eq_add_neg,ne_eq,sub_eq_zero,eq_comm,div_eq_iff (Complex.ofReal_ne_zero.mpr
          (P.pos i).ne'),one_mul]
        exact no i) (by
        refine (P.summable.mul_left ‖z‖).congr fun i => ?_
        rw [norm_neg,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (P.pos i),div_eq_mul_inv])
    apply ne
    simpa [sub_eq_add_neg,gz] using (P.prod z).tprod_eq
  · rintro ⟨i,rfl⟩
    have Z : HasProd (fun j => 1 - (E i:ℂ)/(E j:ℂ)) 0 := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({i} : Finset ℕ)] with s hs
      exact (Finset.prod_eq_zero (Finset.singleton_subset_iff.mp hs) (by
        rw [div_self (Complex.ofReal_ne_zero.mpr (P.pos i).ne'), sub_self])).symm
    exact (div_eq_zero_iff.mp ((P.prod _).unique Z)).resolve_right h.nonzero

theorem lower_ne (t : ℝ) : g (conj ω * t) ≠ 0 := by
  rw [ne_eq,P.root_iff h]
  rintro ⟨n,e⟩
  have im := congrArg Complex.im e
  simp at im
  have zero : t = 0 := by simpa [α_sin.ne'] using im
  rw [zero,Complex.ofReal_zero,mul_zero] at e
  exact Complex.ofReal_ne_zero.mpr (P.pos n).ne' e.symm

end PositiveProduct
end KiwiLean.R406

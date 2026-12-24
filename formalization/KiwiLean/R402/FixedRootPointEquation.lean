module

public import KiwiLean.R402.GenericChartRoot
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

/-!
# R402 §3: a non-dominant generic root comes from a fixed point equation

A failure of injectivity on the three point coordinates gives a nonzero
polynomial relation independent of the remaining two chart coordinates.
After the actual point/chart shear, the primitive numerator of the
generic root factor divides that relation. Additivity of degree in
each of the two unused variables forces the numerator itself to be
independent of both. This constructs its affine point equation without
projective incidence or dimension assumptions.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedRootPointEquation

open MvPolynomial
open DominantRootDifferential GenericChartRoot PrimitiveRootEquation
open scoped Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- The actual substitution of the three affine point coordinates into
the generic graph chart, with t as the ordinary polynomial variable. -/
def graphPointPolynomial (Q : MvPolynomial (Fin 3) K) : (ChartCoeffs K)[X] :=
  chartSplit (toChart (rename pointIndex Q))

private theorem pointIndex_injective : Function.Injective pointIndex :=
  Fin.castLE_injective (by decide : 3 ≤ 5)

private theorem absent_from_pointIndex (i : Fin 5) (outside : 3 ≤ i.val) :
    i ∉ Set.range pointIndex := by
  rintro ⟨j, rfl⟩
  change 3 ≤ j.val at outside
  omega

private theorem degreeOf_point_rename (Q : MvPolynomial (Fin 3) K) (i : Fin 5) (outside : 3 ≤ i.val) :
    (rename pointIndex Q).degreeOf i = 0 := by
  classical
  by_contra ne
  have present := (mem_vars_iff_degreeOf_ne_zero).mpr ne
  obtain ⟨j, _, eq⟩ := mem_vars_rename pointIndex Q present
  exact absent_from_pointIndex i outside ⟨j, eq⟩

/-- The primitive chart equation of any non-dominant root factor is
exactly the pullback of a nonzero affine polynomial in t,x,y. -/
theorem exists_point_equation (g : (FunctionField K)[X]) (nonzero : g ≠ 0)
    (nonDominant : ¬ Function.Injective (((value g).comp toChart).comp (rename pointIndex))) :
    ∃ Q : MvPolynomial (Fin 3) K, Q ≠ 0 ∧ equation g = toChart (rename pointIndex Q) := by
  classical
  obtain ⟨U, V, hUV, unequal⟩ := Function.not_injective_iff.mp nonDominant
  let W := U - V
  have W_ne : W ≠ 0 := sub_ne_zero.mpr unequal
  have relation : value g (toChart (rename pointIndex W)) = 0 := by
    change (((value g).comp toChart).comp (rename pointIndex)) (U - V) = 0
    rw [map_sub, hUV, sub_self]
  obtain ⟨R, hR⟩ := (equation_kernel g nonzero _).mp relation
  let P := toPoint (equation g)
  let S := toPoint R
  have factored : rename pointIndex W = P * S := by
    simpa only [P, S, toPoint_toChart, map_mul] using congrArg (toPoint (K := K)) hR
  have Wrenamed_ne : rename pointIndex W ≠ 0 := fun zero =>
    W_ne (rename_injective _ pointIndex_injective (by simpa only [map_zero] using zero))
  have P_ne : P ≠ 0 := by
    intro zero
    have eq := congrArg (toChart (K := K)) zero
    apply equation_ne_zero g
    simpa only [P, toChart_toPoint, map_zero] using eq
  have S_ne : S ≠ 0 := by
    intro zero
    exact Wrenamed_ne (by rw [factored, zero, mul_zero])
  have no_unused (i : Fin 5) (outside : 3 ≤ i.val) : i ∉ P.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, not_not]
    have eq := degreeOf_point_rename W i outside
    rw [factored, degreeOf_mul_eq P_ne S_ne] at eq
    omega
  have only_point : (↑P.vars : Set (Fin 5)) ⊆ Set.range pointIndex := by
    intro i member
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact (no_unused 3 (by decide) member).elim
    · exact (no_unused 4 (by decide) member).elim
  obtain ⟨Q, same⟩ := exists_rename_eq_of_vars_subset_range P pointIndex pointIndex_injective only_point
  refine ⟨Q, fun zero => P_ne (by rwa [zero, map_zero, eq_comm] at same), ?_⟩
  rw [same]
  exact (toChart_toPoint (equation g)).symm

attribute [local instance] chartNormalization

/-- The actual fraction-field factor equals the point hypersurface
substitution up to a nonzero scalar, not only at a single root. -/
theorem exists_point_equation_scaled (g : (FunctionField K)[X]) (nonzero : g ≠ 0)
    (nonDominant : ¬ Function.Injective (((value g).comp toChart).comp (rename pointIndex))) :
    ∃ Q : MvPolynomial (Fin 3) K, Q ≠ 0 ∧ ∃ c : FunctionField K, c ≠ 0 ∧
      (graphPointPolynomial Q).map (algebraMap (ChartCoeffs K) (FunctionField K)) =
        Polynomial.C c * g := by
  obtain ⟨Q, Q_ne, hQ⟩ := exists_point_equation g nonzero nonDominant
  obtain ⟨c, c_ne, hc⟩ := numerator_map (R := ChartCoeffs K) g nonzero
  refine ⟨Q, Q_ne, c, c_ne, ?_⟩
  rw [graphPointPolynomial, ← hQ, equation, AlgEquiv.apply_symm_apply]
  exact hc

end

end KiwiLean.R402.FixedRootPointEquation

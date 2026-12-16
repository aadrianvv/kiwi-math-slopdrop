module

public import KiwiLean.R402.DominantFixedFactor
public import KiwiLean.R402.ChartFormalRoots
public import KiwiLean.R402.SpecializedRootSlope

@[expose] public section

/-!
# R402 §4: the same finite labels meet or avoid the actual fixed divisor

The finite labels of the localized factors have pairwise distinct
centers. A label over a fixed factor contributes the full formal
power to the actual surface polynomial; a label over a different
factor avoids the surface on the chosen base open. No specializing
a rational function at a possible pole, or assuming off-surface
evaluation, is needed.
-/

set_option autoImplicit false

namespace KiwiLean.R402.DominantSurfaceAtRoots

open scoped BigOperators
open Polynomial
open GrassmannianSquareZero GenericChartRoot
open RationalFactorLocalization LocalizedFormalChart ChartFormalRoots CoprimeFactorSpecialization
open SpecializedRootSlope FormalRootMotion DominantFixedFactor FixedProjectiveEquation
open MixedJetChartSubstitution

noncomputable section

variable {K : Type*} [Field K] {J : Type*}
variable {q : ChartCoeffs K} {base : Chart → K}

theorem root_at_label (opened : MvPolynomial.eval base q ≠ 0)
    (F : J → Polynomial (Localization.Away q)) (monic : ∀ j, (F j).Monic)
    (i : Label opened F) : (factorAtBase opened (F i.1)).eval i.2.val = 0 := by
  classical
  exact (Polynomial.mem_roots ((monic i.1).map _).ne_zero).mp (Multiset.mem_toFinset.mp i.2.property)

theorem factor_nonzero_at_other_label (opened : MvPolynomial.eval base q ≠ 0)
    (F : J → Polynomial (Localization.Away q)) (monic : ∀ j, (F j).Monic)
    (disjoint : ∀ i j, i ≠ j → IsCoprime (F i) (F j))
    (i : Label opened F) (j : J) (ne : i.1 ≠ j) :
    (factorAtBase opened (F j)).eval i.2.val ≠ 0 := by
  intro zero
  have cop : IsCoprime (factorAtBase opened (F i.1)) (factorAtBase opened (F j)) :=
    (disjoint i.1 j ne).map (Polynomial.mapRingHom (specializeAt base opened))
  obtain ⟨a,b,cert⟩ := cop
  have atRoot := congrArg (Polynomial.eval i.2.val) cert
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    root_at_label opened F monic i, zero, mul_zero, mul_zero, add_zero, Polynomial.eval_one] at atRoot
  exact zero_ne_one atRoot

theorem joint_centers_injective (opened : MvPolynomial.eval base q ≠ 0)
    (F : J → Polynomial (Localization.Away q)) (monic : ∀ j, (F j).Monic)
    (disjoint : ∀ i j, i ≠ j → IsCoprime (F i) (F j)) :
    Function.Injective (fun i : Label opened F => i.2.val) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ same
  by_cases eq : i = j
  · subst j
    have roots : a = b := Subtype.ext same
    rw [roots]
  · exfalso
    change a.val = b.val at same
    exact factor_nonzero_at_other_label opened F monic disjoint ⟨i,a⟩ j eq
      (same ▸ root_at_label opened F monic ⟨j,b⟩)

theorem root_of_formal_factor (opened : MvPolynomial.eval base q ≠ 0)
    (F : J → Polynomial (Localization.Away q)) (monic : ∀ j, (F j).Monic)
    (simple : ∀ j, IsCoprime (F j) (F j).derivative)
    (i : Label opened F) (A : Chart → K) :
    ((F i.1).map (formalAt base A opened)).eval (liftedRoot opened F A i) = 0 := by
  have convert : ((A ∘ chartEntry) ∘ chartEntry.symm) = A := by
    funext x
    exact congrArg A (chartEntry.apply_symm_apply x)
  have h := closed_motion_root base opened (F i.1) i.2.val (simple i.1)
    (root_at_label opened F monic i) (A ∘ chartEntry)
  simpa only [closedMotion, convert, liftedRoot] using h

variable [Fintype J]

/-- No arbitrary multiplicity is introduced: the factor at a fixed
label divides to its entire exponent in the actual surface product. -/
theorem formal_power_dvd_fixed_surface (opened : MvPolynomial.eval base q ≠ 0)
    (F : J → Polynomial (Localization.Away q)) (monic : ∀ j, (F j).Monic)
    (simple : ∀ j, IsCoprime (F j) (F j).derivative)
    (m : J → ℕ) (fixed : J → Prop) [DecidablePred fixed]
    (P : MvPolynomial ProjectiveVars K)
    (localProduct : ∀ A : Chart → K, graphLine base A P =
      Polynomial.C (chartFormalLine base A (projectiveRead P).leadingCoeff) *
        ∏ j : {j : J // fixed j}, ((F j.val).map (formalAt base A opened)) ^ m j.val)
    (i : Label opened F) (hi : fixed i.1) (A : Chart → K) :
    (X - C (liftedRoot opened F A i)) ^ m i.1 ∣ graphLine base A P := by
  rw [localProduct A]
  have rootDvd : X - C (liftedRoot opened F A i) ∣ (F i.1).map (formalAt base A opened) :=
    Polynomial.dvd_iff_isRoot.mpr (root_of_formal_factor opened F monic simple i A)
  exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd rootDvd _).trans
    (Finset.dvd_prod_of_mem (fun j : {j : J // fixed j} =>
       ((F j.val).map (formalAt base A opened)) ^ m j.val)
      (Finset.mem_univ ⟨i.1,hi⟩))) _

/-- At every label over a nonselected factor the actual surface
value is nonzero, on the same base where its leading coefficient
was required to survive. -/
theorem frozenGraph_avoids_fixed_surface (opened : MvPolynomial.eval base q ≠ 0)
    (F : J → Polynomial (Localization.Away q)) (monic : ∀ j, (F j).Monic)
    (disjoint : ∀ i j, i ≠ j → IsCoprime (F i) (F j))
    (m : J → ℕ) (fixed : J → Prop) [DecidablePred fixed]
    (P : MvPolynomial ProjectiveVars K)
    (scalar : MvPolynomial.eval base (projectiveRead P).leadingCoeff ≠ 0)
    (localProduct : ∀ A : Chart → K, graphLine base A P =
      Polynomial.C (chartFormalLine base A (projectiveRead P).leadingCoeff) *
        ∏ j : {j : J // fixed j}, ((F j.val).map (formalAt base A opened)) ^ m j.val)
    (i : Label opened F) (hi : ¬ fixed i.1) :
    MvPolynomial.eval (frozenGraph base i.2.val) P ≠ 0 := by
  let A : Chart → K := fun _ => 0
  let z := PowerSeries.C i.2.val
  have frozen := constantCoeff_graphLine base A z P
  rw [PowerSeries.constantCoeff_C, localProduct A, Polynomial.eval_mul, Polynomial.eval_C,
    map_mul, constant_chartFormalLine] at frozen
  rw [← frozen]
  apply mul_ne_zero scalar
  let ψ := (PowerSeries.constantCoeff (R:=K)).comp (Polynomial.evalRingHom z)
  change ψ (∏ j : {j : J // fixed j}, ((F j.val).map (formalAt base A opened)) ^ m j.val) ≠ 0
  rw [map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  rw [map_pow]
  apply pow_ne_zero
  have eval_map_exact : (PowerSeries.constantCoeff (R:=K))
      (((F j.val).map (formalAt base A opened)).eval z) =
      (factorAtBase opened (F j.val)).eval i.2.val := by
    have f := Polynomial.hom_eval₂ ((F j.val).map (formalAt base A opened))
      (RingHom.id (PowerSeries K)) (PowerSeries.constantCoeff (R:=K)) z
    rw [Polynomial.eval₂_id, RingHom.comp_id, ← Polynomial.eval_map, PowerSeries.constantCoeff_C,
      formal_polynomial_specialization] at f
    exact f
  change PowerSeries.constantCoeff (((F j.val).map (formalAt base A opened)).eval z) ≠ 0
  rw [eval_map_exact]
  exact factor_nonzero_at_other_label opened F monic disjoint i j.val
    (fun eq => hi (eq ▸ j.property))

end

end KiwiLean.R402.DominantSurfaceAtRoots

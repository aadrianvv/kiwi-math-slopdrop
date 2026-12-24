module

public import KiwiLean.R402.GenericPoweredFactors
public import KiwiLean.R402.SpecializedRootSlope
public import KiwiLean.R402.ChartFormalRoots
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-!
# One chart point with the exact root powers and all dominant directions

Factor the actual nonzero numerator over the chart function field.
For every generically dominant factor, attach its actual primitive
equation as a zero test, its root derivative and one transverse
numerator as nonzero tests. Descend all factors and tests on one
principal open, intersect with the supplied prior nonempty open,
and choose a point. The finite closed-fibre roots there label all
formal directions. The original equation is the resulting product
with its actual unit leading scalar, and each dominant labelled
root has a nonzero determinant direction at that same chart point.

The hypothesis "dominant" still denotes actual algebraic
independence of the three point coordinates in the generic root
field. The theorem does not classify fixed surfaces or assemble
the mixed-rank contradiction.
-/

namespace KiwiLean.R402.DominantRootOpen

open scoped BigOperators
open R402.GrassmannianSquareZero R402.GenericChartRoot R402.DominantRootDifferential
open R402.GenericPoweredFactors R402.FiniteRootGuards R402.SpecializedRootSlope
open R402.LocalizedFormalChart R402.ChartFormalRoots R402.RationalFactorLocalization
open R402.FormalChartSlope R402.MixedJetDifferential
open Polynomial

noncomputable section

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

abbrev rational (p : Polynomial (ChartCoeffs K)) :=
  p.map (algebraMap (ChartCoeffs K) (FunctionField K))

abbrev Factor (p : Polynomial (ChartCoeffs K)) := ↥(factorSupport (rational p))

def isDominant {p : Polynomial (ChartCoeffs K)} (i : Factor p) : Prop :=
  Function.Injective ((((value i.val).comp toChart).comp (MvPolynomial.rename pointIndex)) :
    MvPolynomial (Fin 3) K →ₐ[K] AdjoinRoot i.val)

private theorem exact_scaled_powers {J : Type*} [Field J] (p : Polynomial J) :
    p = C p.leadingCoeff * ∏ f : ↥(factorSupport p), f.val ^ factorCount p f.val := by
  classical
  have product : (UniqueFactorizationMonoid.normalizedFactors p).prod =
      ∏ f : ↥(factorSupport p), f.val ^ factorCount p f.val := by
    calc
      _ = ∏ f ∈ factorSupport p, f ^ factorCount p f := Finset.prod_multiset_count _
      _ = _ := (Finset.prod_coe_sort (factorSupport p) (fun f => f ^ factorCount p f)).symm
  rw [← product]
  exact (Polynomial.leadingCoeff_mul_prod_normalizedFactors p).symm

/-- Every actual irreducible in the generic equation stays as
its precise original power. The chosen closed roots carry the
same labels for every formal direction; all labels of all
dominant generic factors give genuine nonzero mixed directions. -/
theorem choose_guarded_dominant_root_open (p : Polynomial (ChartCoeffs K)) (pNe : p ≠ 0)
    (priorOpen : ChartCoeffs K) (priorNe : priorOpen ≠ 0) :
    ∃ (q : ChartCoeffs K) (qNe : q ≠ 0) (F : Factor p → Polynomial (Localization.Away q))
      (base : Chart → K) (opened : MvPolynomial.eval base q ≠ 0),
      MvPolynomial.eval base priorOpen ≠ 0 ∧
      (∀ i, (F i).map (awayToFraction qNe) = i.val) ∧
      IsUnit (algebraMap (ChartCoeffs K) (Localization.Away q) p.leadingCoeff) ∧
      (p.map (algebraMap (ChartCoeffs K) (Localization.Away q)) =
        C (algebraMap (ChartCoeffs K) (Localization.Away q) p.leadingCoeff) *
          ∏ i : Factor p, F i ^ factorCount (rational p) i.val) ∧
      (∀ i, (F i).Monic) ∧
      (∀ i, IsCoprime (F i) (F i).derivative) ∧
      (∀ i j, i ≠ j → IsCoprime (F i) (F j)) ∧
      (∀ A : Chart → K,
        ((p.map (algebraMap (ChartCoeffs K) (Localization.Away q))).map (formalAt base A opened)) =
          C (formalAt base A opened (algebraMap (ChartCoeffs K) (Localization.Away q) p.leadingCoeff)) *
            ∏ i : Label opened F, (X-C (liftedRoot opened F A i)) ^ factorCount (rational p) i.1.val) ∧
      (∀ A : Chart → K, ∀ i : Label opened F,
        PowerSeries.constantCoeff (liftedRoot opened F A i) = i.2.val ∧
          rootMultiplicity (liftedRoot opened F A i)
            ((p.map (algebraMap (ChartCoeffs K) (Localization.Away q))).map (formalAt base A opened)) =
            factorCount (rational p) i.1.val) ∧
      (∀ i : Label opened F, isDominant i.1 →
        (transverseDirection ![1,i.2.val] (rootFirstCoefficients (closedMotion base opened (F i.1) i.2.val)) ≠ 0) ∧
        ∀ A : Chart → K,
          PowerSeries.coeff 1 (liftedRoot opened F A i) =
            MvPolynomial.eval A (matrixLinear (rootFirstCoefficients (closedMotion base opened (F i.1) i.2.val)))) := by
  classical
  let : CharZero (FunctionField K) := Algebra.charZero_of_charZero K _
  have rationalNe : rational p ≠ 0 := by
    intro zero
    apply pNe
    apply Polynomial.map_injective (algebraMap (ChartCoeffs K) (FunctionField K))
      (IsFractionRing.injective _ _)
    simpa [rational] using zero
  have basic (i : Factor p) : Irreducible i.val ∧ i.val.Monic ∧ i.val ∣ rational p :=
    (factor_membership _ rationalNe _).mp i.property
  have simple (i : Factor p) : IsCoprime i.val i.val.derivative :=
    factor_derivative_coprime _ rationalNe i
  have disjoint (i j : Factor p) (distinct : i ≠ j) : IsCoprime i.val j.val :=
    factors_pairwise_coprime _ rationalNe i j distinct
  let Dominant := {i : Factor p // isDominant i}
  have guards (i : Dominant) :=
      @generic_guards K _ _ i.val.val ⟨(basic i.val).1⟩ i.property
  choose row rowGuard using fun i : Dominant => (guards i).2.2
  let zeroTest := fun i : Dominant => chartSplit (equation i.val.val)
  let tests : Dominant × Bool → Polynomial (ChartCoeffs K)
    | (i, false) => chartSplit (MvPolynomial.pderiv 0 (equation i.val.val))
    | (i, true) => chartSplit (transverseNumerator (equation i.val.val) (row i))
  have certified (ij : Dominant × Bool) :
      IsCoprime ij.1.val.val ((tests ij).map (algebraMap (ChartCoeffs K) (FunctionField K))) := by
    obtain ⟨i, flag⟩ := ij
    cases flag
    · exact (guards i).2.1
    · exact rowGuard i
  have original : rational p = C (algebraMap (ChartCoeffs K) (FunctionField K) p.leadingCoeff) *
      ∏ i : Factor p, i.val ^ factorCount (rational p) i.val := by
    simpa only [rational, Polynomial.leadingCoeff_map_of_injective (IsFractionRing.injective (ChartCoeffs K) (FunctionField K))] using exact_scaled_powers (rational p)
  obtain ⟨q,qNe,F,lead,scaled,comparison,monic,simpleF,disjointF,zeroF,testsF⟩ :=
    guarded_factorization_descends p pNe (fun i : Factor p => i.val)
      (fun i => factorCount (rational p) i.val) original (fun i => (basic i).2.1) simple disjoint
      (fun i : Dominant => i.val) zeroTest (fun i => (guards i).1)
      (fun ij : Dominant × Bool => ij.1.val) tests certified
  obtain ⟨base, meets⟩ : ∃ A : Chart → K, MvPolynomial.eval A (q * priorOpen) ≠ 0 := by
    by_contra! nowhere
    apply mul_ne_zero qNe priorNe
    apply MvPolynomial.funext
    intro A
    rw [nowhere A, map_zero]
  rw [map_mul, mul_ne_zero_iff] at meets
  let opened := meets.1
  let M := fun i : Factor p => factorCount (rational p) i.val
  let P := ∏ i : Factor p, F i ^ M i
  have Pmonic : P.Monic := Polynomial.monic_prod_of_monic Finset.univ _ (fun i _ => (monic i).pow _)
  refine ⟨q,qNe,F,base,opened,meets.2,comparison,lead,scaled,monic,simpleF,disjointF,?_,?_,?_⟩
  · intro A
    have exactSplit := (chart_powered_formal_labels opened P F M rfl monic simpleF disjointF A).1
    change (p.map (algebraMap (ChartCoeffs K) (Localization.Away q))).map (formalAt base A opened) = _
    rw [scaled, Polynomial.map_mul, Polynomial.map_C, exactSplit]
  · intro A i
    have exactSplit := (chart_powered_formal_labels opened P F M rfl monic simpleF disjointF A)
    refine ⟨exactSplit.2.1 i,?_⟩
    let φ := formalAt base A opened
    have scalar : (C (φ (algebraMap (ChartCoeffs K) (Localization.Away q) p.leadingCoeff))) ≠
        (0 : Polynomial (PowerSeries K)) := Polynomial.C_ne_zero.mpr (lead.map φ).ne_zero
    change rootMultiplicity _ ((p.map (algebraMap (ChartCoeffs K) (Localization.Away q))).map φ) = _
    rw [scaled, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.rootMultiplicity_mul (mul_ne_zero scalar (Pmonic.map φ).ne_zero),
      Polynomial.rootMultiplicity_C, zero_add]
    exact exactSplit.2.2 i
  · intro i dominant
    let j : Dominant := ⟨i.1,dominant⟩
    have root : ((F i.1).map (specializeAt base opened)).eval i.2.val = 0 := by
      apply (Polynomial.mem_roots ((monic i.1).map _).ne_zero).mp
      exact Multiset.mem_toFinset.mp i.2.property
    refine ⟨specialized_determinant_direction base opened (F i.1) i.2.val (simpleF i.1) root
      (equation i.1.val) (row j) (zeroF j) (testsF (j,false)) (testsF (j,true)), ?_⟩
    intro A
    have convert : ((A ∘ chartEntry) ∘ chartEntry.symm) = A := by
      funext x
      exact congrArg A (chartEntry.apply_symm_apply x)
    simpa only [closedMotion, convert, liftedRoot] using
      specialized_root_chart_first base opened (F i.1) i.2.val (simpleF i.1) root
        (equation i.1.val) (zeroF j) (testsF (j,false)) A


/-- The original interface, obtained by forgetting the additional
localized guard certificates in the stronger statement. -/
theorem choose_dominant_root_open (p : Polynomial (ChartCoeffs K)) (pNe : p ≠ 0)
    (priorOpen : ChartCoeffs K) (priorNe : priorOpen ≠ 0) :
    ∃ (q : ChartCoeffs K) (qNe : q ≠ 0) (F : Factor p → Polynomial (Localization.Away q))
      (base : Chart → K) (opened : MvPolynomial.eval base q ≠ 0),
      MvPolynomial.eval base priorOpen ≠ 0 ∧
      (∀ i, (F i).map (awayToFraction qNe) = i.val) ∧
      (∀ A : Chart → K,
        ((p.map (algebraMap (ChartCoeffs K) (Localization.Away q))).map (formalAt base A opened)) =
          C (formalAt base A opened (algebraMap (ChartCoeffs K) (Localization.Away q) p.leadingCoeff)) *
            ∏ i : Label opened F, (X-C (liftedRoot opened F A i)) ^ factorCount (rational p) i.1.val) ∧
      (∀ A : Chart → K, ∀ i : Label opened F,
        PowerSeries.constantCoeff (liftedRoot opened F A i) = i.2.val ∧
          rootMultiplicity (liftedRoot opened F A i)
            ((p.map (algebraMap (ChartCoeffs K) (Localization.Away q))).map (formalAt base A opened)) =
            factorCount (rational p) i.1.val) ∧
      (∀ i : Label opened F, isDominant i.1 →
        transverseDirection ![1,i.2.val] (rootFirstCoefficients (closedMotion base opened (F i.1) i.2.val)) ≠ 0) := by
  obtain ⟨q, qNe, F, base, opened, prior, comparison, _, _, _, _, _, split, mult, transverse⟩ :=
    choose_guarded_dominant_root_open p pNe priorOpen priorNe
  exact ⟨q, qNe, F, base, opened, prior, comparison, split, mult, fun i hi => (transverse i hi).1⟩

end

end KiwiLean.R402.DominantRootOpen

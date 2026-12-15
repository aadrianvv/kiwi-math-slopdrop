module

public import KiwiLean.R402.GrassmannianSquareZero
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

/-!
# Formal lines admit the actual localized rational coefficients

A chart polynomial that is nonzero at A₀ becomes a unit after
substituting the affine formal line A₀+τA, because its constant
coefficient is its value at A₀. Thus the line map extends to the
actual localization away from one common denominator. Taking
constant coefficients recovers specialization at A₀, and polynomial
factorizations over that localization are carried honestly to the
formal line. No nonexistent map from the entire rational function
field to the formal local ring is used.
-/

namespace KiwiLean.R402.LocalizedFormalChart

open scoped BigOperators
open MvPolynomial
open R402.GrassmannianSquareZero

noncomputable section

variable {K : Type*} [Field K]

abbrev ChartRing := MvPolynomial Chart K

/-- Formal linear coordinate substitution A₀+τA. -/
def chartFormalLine (A₀ A : Chart → K) : ChartRing (K:=K) →ₐ[K] PowerSeries K :=
  MvPolynomial.aeval (fun i => PowerSeries.C (A₀ i) + PowerSeries.C (A i) * PowerSeries.X)

private def seriesConstant : PowerSeries K →ₐ[K] K where
  __ := PowerSeries.constantCoeff
  commutes' r := by simp

theorem constant_chartFormalLine (A₀ A : Chart → K) (p : ChartRing (K:=K)) :
    PowerSeries.constantCoeff (chartFormalLine A₀ A p) = MvPolynomial.eval A₀ p := by
  have equality : (seriesConstant (K:=K)).comp (chartFormalLine A₀ A) = MvPolynomial.aeval A₀ := by
    apply MvPolynomial.algHom_ext
    intro i
    change PowerSeries.constantCoeff (chartFormalLine A₀ A (X i)) =
      MvPolynomial.aeval A₀ (X i)
    simp only [chartFormalLine,MvPolynomial.aeval_X,map_add,map_mul,PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X,mul_zero,add_zero]
  exact DFunLike.congr_fun equality p

theorem chartFormalLine_unit (A₀ A : Chart → K) {q : ChartRing (K:=K)}
    (onOpen : MvPolynomial.eval A₀ q ≠ 0) : IsUnit (chartFormalLine A₀ A q) := by
  rw [PowerSeries.isUnit_iff_constantCoeff,constant_chartFormalLine]
  exact onOpen.isUnit

/-- Actual formal evaluation of fractions with powers of the chosen
common chart denominator. -/
def formalAt (A₀ A : Chart → K) {q : ChartRing (K:=K)}
    (onOpen : MvPolynomial.eval A₀ q ≠ 0) : Localization.Away q →+* PowerSeries K :=
  IsLocalization.Away.lift q (g:=(chartFormalLine A₀ A).toRingHom)
    (chartFormalLine_unit A₀ A onOpen)

def specializeAt (A₀ : Chart → K) {q : ChartRing (K:=K)}
    (onOpen : MvPolynomial.eval A₀ q ≠ 0) : Localization.Away q →+* K :=
  IsLocalization.Away.lift q (g:=MvPolynomial.eval A₀) onOpen.isUnit

theorem formalAt_on_polynomial (A₀ A : Chart → K) {q : ChartRing (K:=K)}
    (onOpen : MvPolynomial.eval A₀ q ≠ 0) (p : ChartRing (K:=K)) :
    formalAt A₀ A onOpen (algebraMap _ (Localization.Away q) p) = chartFormalLine A₀ A p :=
  IsLocalization.Away.lift_eq _ _ _

theorem specializeAt_on_polynomial (A₀ : Chart → K) {q : ChartRing (K:=K)}
    (onOpen : MvPolynomial.eval A₀ q ≠ 0) (p : ChartRing (K:=K)) :
    specializeAt A₀ onOpen (algebraMap _ (Localization.Away q) p) = MvPolynomial.eval A₀ p :=
  IsLocalization.Away.lift_eq _ _ _

/-- Exact equality of homomorphisms: formal specialization at τ=0
is ordinary localized specialization at the base. -/
theorem constant_formalAt (A₀ A : Chart → K) {q : ChartRing (K:=K)}
    (onOpen : MvPolynomial.eval A₀ q ≠ 0) :
    (PowerSeries.constantCoeff (R:=K)).comp (formalAt A₀ A onOpen) = specializeAt A₀ onOpen := by
  apply IsLocalization.ringHom_ext (Submonoid.powers q)
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply,formalAt_on_polynomial,specializeAt_on_polynomial,
    constant_chartFormalLine]

theorem formal_polynomial_specialization (A₀ A : Chart → K) {q : ChartRing (K:=K)}
    (onOpen : MvPolynomial.eval A₀ q ≠ 0) (p : Polynomial (Localization.Away q)) :
    (p.map (formalAt A₀ A onOpen)).map (PowerSeries.constantCoeff (R:=K)) =
      p.map (specializeAt A₀ onOpen) := by
  rw [Polynomial.map_map,constant_formalAt]

/-- Supplied powered-squarefree factorizations over the localization
remain those exact powered factorizations along the formal line. -/
theorem formal_polynomial_factorization {J : Type*} [Fintype J] (A₀ A : Chart → K)
    {q : ChartRing (K:=K)} (onOpen : MvPolynomial.eval A₀ q ≠ 0)
    (p : Polynomial (Localization.Away q)) (f : J → Polynomial (Localization.Away q))
    (m : J → ℕ) (factorization : p = ∏ j, f j ^ m j) :
    p.map (formalAt A₀ A onOpen) = ∏ j, (f j).map (formalAt A₀ A onOpen) ^ m j := by
  rw [factorization]
  change (Polynomial.mapRingHom (formalAt A₀ A onOpen)) (∏ j, f j ^ m j) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact Polynomial.map_pow _ _

end

end KiwiLean.R402.LocalizedFormalChart

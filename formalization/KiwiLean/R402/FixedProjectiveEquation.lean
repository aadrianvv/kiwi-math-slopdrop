module

public import KiwiLean.R402.FixedRootGraphDegree
public import KiwiLean.R402.GenericPoweredFactors
public import KiwiLean.R401.ApolarTrace

@[expose] public section

/-!
# R402 §3–5: assemble the actual fixed projective equation

Every non-dominant generic factor gives a point polynomial of the
correct degree. Homogenize it in the original four variables and verify
its entire evaluation on [1:t] in the generic line. Multiplying these
forms with the original factor exponents yields one homogeneous
equation of degree exactly b, with generic restriction equal to the
actual equation up to a nonzero scalar.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedProjectiveEquation

open MvPolynomial Finset
open DominantRootDifferential GenericChartRoot FixedRootPointEquation
open FixedRootGraphDegree GenericPoweredFactors R401.ApolarTrace GrassmannianSquareZero
open scoped Polynomial BigOperators

noncomputable section

variable {K : Type*} [Field K]

abbrev ProjectiveVars := Fin 2 ⊕ Fin 2

/-- Slot 0 of the left block is the homogenizing coordinate. -/
def affinePointIndex : Fin 3 → ProjectiveVars :=
  ![Sum.inl 1, Sum.inr 0, Sum.inr 1]

def projectiveCoordinate (K : Type*) [Field K] : ProjectiveVars → (ChartCoeffs K)[X] :=
  Sum.elim (![1, Polynomial.X]) (![graphCoordinate 1, graphCoordinate 2])

/-- Dehomogenized generic graph restriction of an ambient form. -/
def projectiveRead : MvPolynomial ProjectiveVars K →ₐ[K] (ChartCoeffs K)[X] :=
  MvPolynomial.aeval (projectiveCoordinate K)

def fieldProjectiveRead : MvPolynomial ProjectiveVars K →+* (FunctionField K)[X] :=
  (Polynomial.mapRingHom (algebraMap (ChartCoeffs K) (FunctionField K))).comp
    (projectiveRead (K := K)).toRingHom

@[simp] theorem projectiveRead_homogenizer :
    projectiveRead (MvPolynomial.X (Sum.inl 0) : MvPolynomial ProjectiveVars K) = 1 := by
  simp [projectiveRead, projectiveCoordinate]

theorem projectiveRead_rename (Q : MvPolynomial (Fin 3) K) :
    projectiveRead (rename affinePointIndex Q) = graphPointPolynomial Q := by
  rw [graphPointPolynomial_eq_aeval]
  have eq : (projectiveRead (K := K)).comp (rename affinePointIndex) =
      MvPolynomial.aeval graphCoordinate := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [projectiveRead, projectiveCoordinate, affinePointIndex, graphCoordinate]
  exact DFunLike.congr_fun eq Q

/-- Homogenize a point equation into the original four-variable space,
at its actual total degree. -/
def projectiveLift (Q : MvPolynomial (Fin 3) K) : H ProjectiveVars K Q.totalDegree :=
  ⟨∑ m ∈ Q.support, rename affinePointIndex (monomial m (Q.coeff m)) *
      MvPolynomial.X (Sum.inl 0) ^ (Q.totalDegree - m.degree), by
    apply IsHomogeneous.sum
    intro m hm
    have hmono := (isHomogeneous_monomial (Q.coeff m) (rfl : m.degree = m.degree)).rename_isHomogeneous
      (f := affinePointIndex)
    have hx := (isHomogeneous_X K (Sum.inl 0 : ProjectiveVars)).pow (Q.totalDegree - m.degree)
    have bound : m.degree ≤ Q.totalDegree := le_totalDegree hm
    simpa only [one_mul, Nat.add_sub_of_le bound] using hmono.mul hx⟩

@[simp] theorem projectiveRead_lift (Q : MvPolynomial (Fin 3) K) :
    projectiveRead (projectiveLift Q).val = graphPointPolynomial Q := by
  change projectiveRead (∑ m ∈ Q.support, rename affinePointIndex (monomial m (Q.coeff m)) *
      MvPolynomial.X (Sum.inl 0) ^ (Q.totalDegree - m.degree)) = _
  simp only [map_sum, map_mul, map_pow, projectiveRead_homogenizer, one_pow, mul_one,
    projectiveRead_rename]
  let f := ((chartSplit (K := K)).toAlgHom.comp toChart).comp (rename pointIndex)
  change (∑ m ∈ Q.support, f (monomial m (Q.coeff m))) = f Q
  rw [← map_sum, ← Q.as_sum]

/-- Projectivize one actual non-dominant factor, with its original degree. -/
theorem exists_projective_factor (g : (FunctionField K)[X]) (nonzero : g ≠ 0)
    (nonDominant : ¬ Function.Injective (((value g).comp toChart).comp (rename pointIndex))) :
    ∃ P : H ProjectiveVars K g.natDegree, ∃ c : FunctionField K, c ≠ 0 ∧
      fieldProjectiveRead P.val = Polynomial.C c * g := by
  obtain ⟨Q, Q_ne, c, c_ne, hQ⟩ := exists_point_equation_scaled g nonzero nonDominant
  have cmp := congrArg Polynomial.natDegree hQ
  rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
    graphPointPolynomial_natDegree Q Q_ne, Polynomial.natDegree_C_mul c_ne] at cmp
  let P : H ProjectiveVars K g.natDegree :=
    ⟨(projectiveLift Q).val, cmp ▸ (projectiveLift Q).property⟩
  refine ⟨P, c, c_ne, ?_⟩
  change (projectiveRead (projectiveLift Q).val).map
    (algebraMap (ChartCoeffs K) (FunctionField K)) = _
  rw [projectiveRead_lift]
  exact hQ

/-- If every generic factor is non-dominant, their projective equations,
with precisely the original multiplicities, form the whole fixed
equation of degree b. Its nonzero scalar is an actual field equality,
not just vanishing at a selected root. -/
theorem exists_fixed_projective_equation (g : (FunctionField K)[X]) (monic : g.Monic)
    (nonDominant : ∀ i : ↥(factorSupport g),
      ¬ Function.Injective (((value i.val).comp toChart).comp (rename pointIndex))) :
    ∃ P : H ProjectiveVars K g.natDegree, P.val ≠ 0 ∧ ∃ c : FunctionField K, c ≠ 0 ∧
      fieldProjectiveRead P.val = Polynomial.C c * g := by
  classical
  have chooseFactor (i : ↥(factorSupport g)) :
      ∃ P : H ProjectiveVars K i.val.natDegree, ∃ c : FunctionField K, c ≠ 0 ∧
        fieldProjectiveRead P.val = Polynomial.C c * i.val :=
    exists_projective_factor i.val ((factor_membership g monic.ne_zero i.val).mp i.property).1.ne_zero
      (nonDominant i)
  choose P c c_ne exactFactor using chooseFactor
  let whole : MvPolynomial ProjectiveVars K :=
    ∏ i : ↥(factorSupport g), (P i).val ^ factorCount g i.val
  have whole_grade : whole.IsHomogeneous g.natDegree := by
    rw [degree_of_powered_factorization g monic]
    apply IsHomogeneous.prod
    intro i _
    simpa only [Nat.mul_comm] using
      ((show (P i).val.IsHomogeneous i.val.natDegree from (P i).property).pow (factorCount g i.val))
  let scalar : FunctionField K := ∏ i : ↥(factorSupport g), (c i) ^ factorCount g i.val
  have scalar_ne : scalar ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => pow_ne_zero _ (c_ne i))
  have whole_eval : fieldProjectiveRead whole = Polynomial.C scalar * g := by
    simp only [whole, map_prod, map_pow, exactFactor, mul_pow, Finset.prod_mul_distrib]
    have scalar_image : (∏ i : ↥(factorSupport g), Polynomial.C (c i) ^ factorCount g i.val) =
        Polynomial.C scalar := by
      dsimp only [scalar]
      rw [map_prod]
      exact Finset.prod_congr rfl (fun _ _ => (map_pow Polynomial.C _ _).symm)
    rw [scalar_image, ← powered_factorization g monic]
  have whole_ne : whole ≠ 0 := by
    intro zero
    rw [zero, map_zero] at whole_eval
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr scalar_ne) monic.ne_zero whole_eval.symm
  exact ⟨⟨whole, whole_grade⟩, whole_ne, scalar, scalar_ne, whole_eval⟩

end

end KiwiLean.R402.FixedProjectiveEquation

module

public import KiwiLean.R401.InverseSystemQuotient

@[expose] public section

/-!
# R401: adjoining one free variable

The degree-l quotient in the larger polynomial ring is the sum of the
old quotient pieces in degrees 0 through l. The proof constructs the
actual coefficient map, its kernel, and a surjection.
-/

namespace KiwiLean.R401.FreeVariableHilbert

open scoped BigOperators
open Module PencilNecessity PencilMacaulayReduction InverseSystemQuotient ColexShadow

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {σ : Type*}

/-- Extend the ideal to one free variable by taking the kernel of the
actual coefficientwise quotient map. -/
def addedVariableIdeal (I : Ideal (MvPolynomial σ K)) : Ideal (MvPolynomial (Option σ) K) :=
  RingHom.ker ((Polynomial.mapRingHom (Ideal.Quotient.mk I)).comp
    (MvPolynomial.optionEquivLeft K σ).toRingHom)

theorem mem_addedVariableIdeal (I : Ideal (MvPolynomial σ K)) (p : MvPolynomial (Option σ) K) :
    p ∈ addedVariableIdeal I ↔ ∀ i, ((MvPolynomial.optionEquivLeft K σ p).coeff i) ∈ I := by
  change Polynomial.map (Ideal.Quotient.mk I) (MvPolynomial.optionEquivLeft K σ p) = 0 ↔ _
  constructor
  · intro h i
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← Polynomial.coeff_map, h, Polynomial.coeff_zero]
  · intro h
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h i)

private theorem degree_optionElim [Fintype σ] (x : σ →₀ ℕ) (i : ℕ) :
    (x.optionElim i).degree = x.degree+i := by
  classical
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_option]
  simp only [Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some, add_comm]

/-- Coefficient y^i of the homogeneous degree-l component is the
degree-(l−i) component of the coefficient, or zero for i>l. -/
theorem homogeneousComponent_optionCoeff [Fintype σ] (p : MvPolynomial (Option σ) K) (l i : ℕ) :
    (MvPolynomial.optionEquivLeft K σ (MvPolynomial.homogeneousComponent l p)).coeff i =
      if i ≤ l then MvPolynomial.homogeneousComponent (l-i)
        ((MvPolynomial.optionEquivLeft K σ p).coeff i) else 0 := by
  classical
  ext a
  rw [MvPolynomial.optionEquivLeft_coeff_coeff, MvPolynomial.coeff_homogeneousComponent, degree_optionElim]
  by_cases bound : i ≤ l
  · rw [ite_eq_left bound, MvPolynomial.coeff_homogeneousComponent,
      MvPolynomial.optionEquivLeft_coeff_coeff]
    simp only [show (a.degree+i=l) ↔ a.degree=l-i by omega]
  · rw [ite_eq_right bound, AddMonoidAlgebra.coeff_zero, ite_eq_right (by omega : ¬ a.degree+i=l)]
    rfl

theorem addedVariableIdeal_homogeneous [Fintype σ] (I : Ideal (MvPolynomial σ K))
    (hom : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ K)) :
    (addedVariableIdeal I).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Option σ) K) := by
  intro l p hp
  rw [decompose_eq_component, mem_addedVariableIdeal]
  intro i
  rw [homogeneousComponent_optionCoeff]
  by_cases bound : i ≤ l
  · rw [ite_eq_left bound]
    exact MvPolynomial.homogeneousComponent_mem_of_mem hom ((mem_addedVariableIdeal I p).mp hp i) _
  · rw [ite_eq_right bound]
    exact Ideal.zero_mem _

def coeffLinear (i : ℕ) : Polynomial (MvPolynomial σ K) →ₗ[K] MvPolynomial σ K where
  toFun p := p.coeff i
  map_add' p q := Polynomial.coeff_add p q i
  map_smul' r p := Polynomial.coeff_smul r p i

/-- Restrict the coefficient map to homogeneous pieces of the indicated degree. -/
def homogeneousCoeff [Fintype σ] (l : ℕ) (i : Fin (l+1)) :
    MvPolynomial.homogeneousSubmodule (Option σ) K l →ₗ[K]
    MvPolynomial.homogeneousSubmodule σ K (l-i.val) :=
  (((coeffLinear i.val).comp (MvPolynomial.optionEquivLeft K σ).toLinearMap).domRestrict
      (MvPolynomial.homogeneousSubmodule (Option σ) K l)).codRestrict _ (fun p => by
    change (MvPolynomial.optionEquivLeft K σ (p : MvPolynomial (Option σ) K)).coeff i.val ∈ _
    have h := homogeneousComponent_optionCoeff (p : MvPolynomial (Option σ) K) l i.val
    rw [MvPolynomial.homogeneousComponent_eq_self p.property, ite_eq_left (by omega : i.val≤l)] at h
    rw [h]; exact MvPolynomial.homogeneousComponent_mem _ _)

theorem homogeneous_coeff_eq_zero_above [Fintype σ] {p : MvPolynomial (Option σ) K}
    {l i : ℕ} (hp : p ∈ MvPolynomial.homogeneousSubmodule (Option σ) K l) (hi : l < i) :
    (MvPolynomial.optionEquivLeft K σ p).coeff i = 0 := by
  have h := homogeneousComponent_optionCoeff p l i
  rwa [MvPolynomial.homogeneousComponent_eq_self hp, ite_eq_right (not_le_of_gt hi)] at h

/-- The free-variable coefficient map, reduced in each old quotient. -/
def quotientCoefficientMap [Fintype σ] (I : Ideal (MvPolynomial σ K)) (l : ℕ) :
    MvPolynomial.homogeneousSubmodule (Option σ) K l →ₗ[K]
      (∀ i : Fin (l+1), quotientPiece I (l-i.val)) :=
  LinearMap.pi fun i =>
    ((I.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule σ K (l-i.val)).subtype).mkQ.comp
      (homogeneousCoeff l i)

@[simp] theorem quotientCoefficientMap_apply [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) (l : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Option σ) K l) (i : Fin (l+1)) :
    quotientCoefficientMap I l p i = Submodule.Quotient.mk (homogeneousCoeff l i p) := rfl

theorem ker_quotientCoefficientMap [Fintype σ] (I : Ideal (MvPolynomial σ K)) (l : ℕ) :
    (quotientCoefficientMap I l).ker =
      ((addedVariableIdeal I).restrictScalars K).comap
        (MvPolynomial.homogeneousSubmodule (Option σ) K l).subtype := by
  ext p
  rw [LinearMap.mem_ker]
  change (quotientCoefficientMap I l) p = 0 ↔ (p : MvPolynomial (Option σ) K) ∈ addedVariableIdeal I
  rw [mem_addedVariableIdeal]
  constructor
  · intro h i
    by_cases il : i ≤ l
    · let a : Fin (l+1) := ⟨i, by omega⟩
      have atA := congrFun h a
      rw [quotientCoefficientMap_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero] at atA
      exact atA
    · rw [homogeneous_coeff_eq_zero_above p.property (by omega : l < i)]
      exact Ideal.zero_mem _
  · intro h
    funext i
    rw [quotientCoefficientMap_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact h i.val


private theorem optionRename_some (p : MvPolynomial σ K) :
    MvPolynomial.optionEquivLeft K σ (MvPolynomial.rename Option.some p) = Polynomial.C p := by
  have h : (MvPolynomial.optionEquivLeft K σ).toAlgHom.comp (MvPolynomial.rename Option.some) =
      Polynomial.CAlgHom (R := K) (A := MvPolynomial σ K) := by
    apply MvPolynomial.algHom_ext
    intro i
    change MvPolynomial.optionEquivLeft K σ (MvPolynomial.rename Option.some (MvPolynomial.X i)) =
      Polynomial.C (MvPolynomial.X i)
    rw [MvPolynomial.rename_X, MvPolynomial.optionEquivLeft_X_some]
  exact DFunLike.congr_fun h p

private theorem rename_mul_y_homogeneous (l : ℕ) (i : Fin (l+1))
    (p : MvPolynomial.homogeneousSubmodule σ K (l-i.val)) :
    MvPolynomial.rename Option.some (p : MvPolynomial σ K) *
      MvPolynomial.X (none : Option σ)^i.val ∈ MvPolynomial.homogeneousSubmodule (Option σ) K l := by
  have rhs : (MvPolynomial.X (none : Option σ) : MvPolynomial (Option σ) K)^i.val ∈
      MvPolynomial.homogeneousSubmodule (Option σ) K i.val := by
    rw [← MvPolynomial.homogeneousSubmodule_one_pow]
    exact Submodule.pow_mem_pow _ (MvPolynomial.isHomogeneous_X K (none : Option σ)) _
  have lhs : MvPolynomial.rename Option.some (p : MvPolynomial σ K) ∈
      MvPolynomial.homogeneousSubmodule (Option σ) K (l-i.val) :=
    MvPolynomial.IsHomogeneous.rename_isHomogeneous p.property
  have prod := MvPolynomial.homogeneousSubmodule_mul (l-i.val) i.val (Submodule.mul_mem_mul lhs rhs)
  rwa [show l-i.val+i.val=l by omega] at prod

/-- Assemble chosen representatives as a polynomial in the new variable. -/
theorem quotientCoefficientMap_surjective [Fintype σ] (I : Ideal (MvPolynomial σ K)) (l : ℕ) :
    Function.Surjective (quotientCoefficientMap I l) := by
  classical
  intro z
  have lifts : ∀ i, ∃ p : MvPolynomial.homogeneousSubmodule σ K (l-(i : Fin (l+1)).val),
      Submodule.Quotient.mk p = z i := by
    intro i
    exact Submodule.mkQ_surjective _ (z i)
  choose p hp using lifts
  let y (i : Fin (l+1)) := MvPolynomial.rename Option.some (p i : MvPolynomial σ K) *
    MvPolynomial.X (none : Option σ)^i.val
  have inDegree : (∑ i, y i) ∈ MvPolynomial.homogeneousSubmodule (Option σ) K l := by
    apply Submodule.sum_mem
    intro i _
    exact rename_mul_y_homogeneous l i (p i)
  refine ⟨⟨∑ i, y i,inDegree⟩, ?_⟩
  funext i
  rw [quotientCoefficientMap_apply, ← hp i]
  congr 1
  apply Subtype.ext
  change (MvPolynomial.optionEquivLeft K σ (∑ j, y j)).coeff i.val = (p i : MvPolynomial σ K)
  simp only [y, map_sum, map_mul, map_pow, optionRename_some, MvPolynomial.optionEquivLeft_X_none,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro j _ jDifferent
    have ne : j.val ≠ i.val := fun same => jDifferent (Fin.ext same)
    rw [ite_eq_right ne]
  · simp

set_option maxSynthPendingDepth 3 in
/-- Appending one variable replaces each Hilbert entry by a cumulative sum. -/
theorem addedVariable_finrank [Fintype σ] (I : Ideal (MvPolynomial σ K)) (l : ℕ) :
    finrank K (quotientPiece (addedVariableIdeal I) l) =
      ∑ r ∈ Finset.range (l+1), finrank K (quotientPiece I r) := by
  have e := (quotientCoefficientMap I l).quotKerEquivOfSurjective
    (quotientCoefficientMap_surjective I l)
  let finitePiece (a : ℕ) : Module.Finite K (MvPolynomial.homogeneousSubmodule σ K a) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg σ K a)
  have rank := e.finrank_eq
  change finrank K (_ ⧸ (quotientCoefficientMap I l).ker) = _ at rank
  rw [ker_quotientCoefficientMap, Module.finrank_pi_fintype K,
    Fin.sum_univ_eq_sum_range (fun r => finrank K (quotientPiece I (l-r)))] at rank
  change finrank K (quotientPiece (addedVariableIdeal I) l) =
    (∑ r ∈ Finset.range (l+1), finrank K (quotientPiece I (l-r))) at rank
  rw [rank]
  calc
    _ = ∑ r ∈ Finset.range (l+1), finrank K (quotientPiece I (l+1-1-r)) := by
      apply Finset.sum_congr rfl
      intro r _
      exact congrArg (fun a => finrank K (quotientPiece I a)) (by omega : l-r=l+1-1-r)
    _ = _ := Finset.sum_range_reflect (fun r => finrank K (quotientPiece I r)) (l+1)

/-- The sole external input: the ordinary adjacent-degree Macaulay
theorem for homogeneous quotients of a finite-variable polynomial ring. -/
def MacaulayHilbertGrowth (K : Type*) [Field K] : Prop :=
  ∀ (σ : Type) [Fintype σ] (I : Ideal (MvPolynomial σ K)),
    I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ K) →
    ∀ l, 0 < l →
      finrank K (quotientPiece I (l+1)) ≤ macaulayRaise l (finrank K (quotientPiece I l))

/-- Apply ordinary Macaulay to the actual annihilator ideal or its
one-free-variable extension. No special growth law of slices is needed. -/
theorem inverseSystemMacaulay_of_hilbertGrowth {A : Type*} [CommRing A] [Algebra K A]
    [FiniteDimensional K A] (growth : MacaulayHilbertGrowth K) {d : ℕ}
    (S : GradedSource K A d) : InverseSystemMacaulay S := by
  intro E stable added l positive
  let e := Module.finBasis K (S.piece 1)
  let I := annihilatingIdeal S E e stable
  have hom := annihilatingIdeal_homogeneous S E e stable
  cases added with
  | false =>
    have h := growth _ I hom l positive
    change finrank K (E (l+1)) ≤ macaulayRaise l (finrank K (E l))
    simpa only [I, annihilatingIdeal_finrank] using h
  | true =>
    have h := growth _ (addedVariableIdeal I) (addedVariableIdeal_homogeneous I hom) l positive
    change (∑ a ∈ Finset.range (l+2), finrank K (E a)) ≤
      macaulayRaise l (∑ a ∈ Finset.range (l+1), finrank K (E a))
    simpa only [addedVariable_finrank, I, annihilatingIdeal_finrank] using h

/-- The exact source necessity certificate, assuming only ordinary
Macaulay at the external Hilbert-growth step. -/
theorem exists_numerical_certificate_of_hilbertGrowth {A : Type*} [CommRing A] [Algebra K A]
    [Infinite K] [FiniteDimensional K A] (growth : MacaulayHilbertGrowth K)
    {d : ℕ} (S : GradedSource K A d) (aboveTop : S.piece (d+1) = ⊥)
    {i j : ℕ} (iPositive : 0 < i) (iBeforeJ : i < j) (firstHalf : 2*j ≤ d)
    (char : GoodCharacteristic K d) (drop : finrank K (S.piece j) < finrank K (S.piece i)) :
    Nonempty (NumericalCertificate i j d (finrank K (S.piece i))
      (finrank K (S.piece i) - finrank K (S.piece j))) :=
  exists_numerical_certificate_of_drop S aboveTop (inverseSystemMacaulay_of_hilbertGrowth growth S)
    iPositive iBeforeJ firstHalf char drop


end

end KiwiLean.R401.FreeVariableHilbert

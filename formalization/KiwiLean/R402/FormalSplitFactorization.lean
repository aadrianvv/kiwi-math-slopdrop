module

public import KiwiLean.R402.FormalRootMotion
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

/-!
# Split monic factors and prescribed repeated powers along a formal line

With a supplied full list of distinct simple specialized roots, the
actual formal root lifts are pairwise separated by units. Their
linear factors are coprime and exhaust the monic polynomial by
degree. A *supplied factorization into powers of such factors*
then retains its specified root multiplicities exactly. This does
not infer multiplicity stability from a repeated special fiber.
-/

namespace KiwiLean.R402.FormalSplitFactorization

open scoped BigOperators
open Polynomial R402.FormalRootMotion

noncomputable section

variable {K : Type*} [Field K]

/-- A monic polynomial with a complete list of simple distinct
specialized roots is exactly the product of the actual formal lifts. -/
theorem monic_eq_product_formalRoots {I : Type*} [Fintype I]
    (p : Polynomial (PowerSeries K)) (monic : p.Monic) (a : I → K)
    (distinct : Function.Injective a)
    (degree : (p.map (PowerSeries.constantCoeff (R:=K))).natDegree = Fintype.card I)
    (roots : ∀ i, (p.map (PowerSeries.constantCoeff (R:=K))).eval (a i) = 0)
    (simple : ∀ i, baseSlope p (a i) ≠ 0) :
    p = ∏ i, (X - C (formalRoot p (a i))) := by
  classical
  let f := fun i => (X - C (formalRoot p (a i)) : Polynomial (PowerSeries K))
  have monicProduct : (∏ i, f i).Monic :=
    monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have productDegree : (∏ i, f i).natDegree = p.natDegree := by
    rw [natDegree_prod_of_monic Finset.univ f (fun i _ => monic_X_sub_C _)]
    simp only [f,natDegree_X_sub_C,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,mul_one]
    rw [monic.natDegree_map] at degree
    exact degree.symm
  have productDvd : (∏ i, f i) ∣ p := by
    apply Fintype.prod_dvd_of_coprime
    · intro i j ne
      have unit : IsUnit (formalRoot p (a i) - formalRoot p (a j)) := by
        apply PowerSeries.isUnit_iff_constantCoeff.mpr
        rw [map_sub,formalRoot_constant,formalRoot_constant]
        exact (sub_ne_zero.mpr (distinct.ne ne)).isUnit
      exact isCoprime_X_sub_C_of_isUnit_sub unit
    · intro i
      apply dvd_iff_isRoot.mpr
      exact formalRoot_eval_zero p (a i) (roots i) (simple i)
  exact (eq_of_dvd_of_natDegree_le_of_leadingCoeff productDvd productDegree.ge
    (monicProduct.leadingCoeff.trans monic.leadingCoeff.symm)).symm

private theorem rootMultiplicity_prod_monic {I : Type*} [DecidableEq I] (s : Finset I)
    (f : I → Polynomial (PowerSeries K)) (monic : ∀ i∈s, (f i).Monic) (z : PowerSeries K) :
    rootMultiplicity z (∏ i ∈ s, f i) = ∑ i ∈ s, rootMultiplicity z (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi previous =>
    have mono_i := monic i (Finset.mem_insert_self i s)
    have mono_s (j) (hj : j∈s) := monic j (Finset.mem_insert_of_mem hj)
    have productNe := (monic_prod_of_monic s f mono_s).ne_zero
    rw [Finset.prod_insert hi,Finset.sum_insert hi,rootMultiplicity_mul (mul_ne_zero mono_i.ne_zero productNe),
      previous mono_s]

/-- Disjoint supplied squarefree factors may occur to prescribed
powers. Their lifted roots, labelled by both factor and root, have
exactly those multiplicities in the original product. -/
theorem powered_formal_roots {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)]
    (p : Polynomial (PowerSeries K)) (pieces : J → Polynomial (PowerSeries K)) (m : J → ℕ)
    (factorization : p = ∏ j, pieces j ^ m j)
    (monic : ∀ j, (pieces j).Monic) (a : (j : J) → I j → K)
    (jointDistinct : Function.Injective (fun z : Σ j, I j => a z.1 z.2))
    (degree : ∀ j, ((pieces j).map (PowerSeries.constantCoeff (R:=K))).natDegree = Fintype.card (I j))
    (roots : ∀ j i, ((pieces j).map (PowerSeries.constantCoeff (R:=K))).eval (a j i) = 0)
    (simple : ∀ j i, baseSlope (pieces j) (a j i) ≠ 0) :
    let z := fun i : Σ j, I j => formalRoot (pieces i.1) (a i.1 i.2)
    (p = ∏ i : Σ j, I j, (X-C (z i)) ^ m i.1) ∧
      (∀ i, PowerSeries.constantCoeff (z i) = a i.1 i.2) ∧
      ∀ i, rootMultiplicity (z i) p = m i.1 := by
  classical
  let z := fun i : Σ j, I j => formalRoot (pieces i.1) (a i.1 i.2)
  have onEach (j : J) : Function.Injective (a j) := by
    intro v w same
    have keys : (⟨j,v⟩ : Σ j, I j) = ⟨j,w⟩ := jointDistinct same
    cases keys
    rfl
  have atConstants (i : Σ j, I j) : PowerSeries.constantCoeff (z i) = a i.1 i.2 :=
    formalRoot_constant _ _
  have liftedDistinct : Function.Injective z := by
    intro i j eq
    apply jointDistinct
    change a i.1 i.2 = a j.1 j.2
    rw [← atConstants i,← atConstants j,eq]
  have remaining (j : J) : pieces j = ∏ i : I j, (X-C (z ⟨j,i⟩)) :=
    monic_eq_product_formalRoots (pieces j) (monic j) (a j) (onEach j) (degree j) (roots j) (simple j)
  have product : p = ∏ i : Σ j, I j, (X-C (z i)) ^ m i.1 := by
    rw [factorization,Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro j _
    rw [remaining j]
    change (∏ i : I j, (X-C (z ⟨j,i⟩))) ^ m j = ∏ i : I j, (X-C (z ⟨j,i⟩)) ^ m j
    rw [Finset.prod_pow]
  refine ⟨product,atConstants,?_⟩
  intro i
  rw [product,rootMultiplicity_prod_monic _ _ (fun j _ => (monic_X_sub_C (z j)).pow (m j.1))]
  rw [Finset.sum_eq_single i]
  · exact rootMultiplicity_X_sub_C_pow _ _
  · intro j _ ne
    apply rootMultiplicity_eq_zero
    change ((X-C (z j))^m j.1).eval (z i) ≠ 0
    rw [eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (liftedDistinct.ne ne.symm))
  · simp

end

end KiwiLean.R402.FormalSplitFactorization

module

public import KiwiLean.R192.MixedDiscriminantNormalized
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# Product integration of the actual mixed discriminant

The normalized polarization is separately linear and continuous.
For the finite product Fubini identity, expand its existing exact
permutation formula, then reindex each determinant term by its
slot. The two permutations ensure that each scalar factor reads
exactly one matrix entry from each separately integrated slot.
Thus entrywise integrability makes every term, and hence the actual
mixed integrand, Bochner integrable on the product space.
-/

namespace KiwiLean.R192.MixedDiscriminantIntegral

open MeasureTheory Matrix
open R192.MixedDiscriminantExpansion R192.MixedDiscriminantPermutation
open R192.MixedDiscriminantPositivity R192.MixedDiscriminantNormalized
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}

/-- The contribution of slot `i` in one determinant term of a
bijective selection. -/
def selectedEntry (selection permutation : Equiv.Perm (Fin n)) (i : Fin n) (A : Slot n) : ℝ :=
  A (selection.symm i) (permutation.symm (selection.symm i))

theorem det_selected_by_slot (A : Fin n → Slot n) (selection : Equiv.Perm (Fin n)) :
    (selectedRows A selection).det =
      ∑ p : Equiv.Perm (Fin n), ((Equiv.Perm.sign p : ℤ) : ℝ) *
        ∏ i, selectedEntry selection p i (A i) := by
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro p _
  apply congrArg (((Equiv.Perm.sign p : ℤ) : ℝ) * ·)
  simpa only [selectedRows, selectedEntry, Equiv.trans_apply, Equiv.symm_apply_apply] using
    (p.trans selection).prod_comp (fun i => selectedEntry selection p i (A i))

/-- The project's normalized polarization, as a multilinear map. -/
def mixedMultilinear (n : ℕ) : MultilinearMap ℝ (fun _ : Fin n => Slot n) ℝ := by
  let canonical : DecidableEq (Fin n) := inferInstance
  refine ⟨mixed,?_,?_⟩
  · intro dec A i B C
    have eqDec : dec = canonical := Subsingleton.elim _ _
    rw [eqDec]
    simp only [mixed, unnormalizedMixed_update_add, add_div]
  · intro dec A i t B
    have eqDec : dec = canonical := Subsingleton.elim _ _
    rw [eqDec]
    simp only [mixed, unnormalizedMixed_update_smul, smul_eq_mul, mul_div_assoc]

/-- The actual continuous multilinear polarization. -/
def mixedContinuous (n : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin n => Slot n) ℝ where
  toMultilinearMap := mixedMultilinear n
  cont := by
    change Continuous (fun A : Fin n → Slot n => mixed A)
    simp_rw [mixed, unnormalizedMixed_eq_perm_sum, det_selected_by_slot, selectedEntry]
    refine (continuous_finsetSum _ ?_).div_const _
    intro g _
    refine continuous_finsetSum _ ?_
    intro p _
    refine continuous_const.mul (continuous_finsetProd _ ?_)
    intro i _
    exact (continuous_apply i).matrix_elem _ _

theorem mixed_smul_slots (A : Fin n → Slot n) (c : Fin n → ℝ) :
    mixed (fun i => c i • A i) = (∏ i, c i) * mixed A :=
  (mixedMultilinear n).map_smul_univ c A

/-- A single matrix entry is a continuous linear functional in
the operator norm. -/
def entryFunctional (i j : Fin n) : Slot n →L[ℝ] ℝ :=
  (show Slot n →ₗ[ℝ] ℝ from
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

theorem entryFunctional_apply (i j : Fin n) (A : Slot n) :
    entryFunctional i j A = A i j := rfl

section Product

variable {X : Fin n → Type*} {mX : ∀ i, MeasurableSpace (X i)}
variable (μ : ∀ i, Measure (X i))
variable (A : ∀ i, X i → Slot n) (integrable : ∀ i, Integrable (A i) (μ i))
include integrable

private theorem slot_integrable (g p : Equiv.Perm (Fin n)) (i : Fin n) :
    Integrable (fun x => selectedEntry g p i (A i x)) (μ i) :=
  (entryFunctional (g.symm i) (p.symm (g.symm i))).integrable_comp (integrable i)

private theorem integral_entry (g p : Equiv.Perm (Fin n)) (i : Fin n) :
    (∫ x, selectedEntry g p i (A i x) ∂(μ i)) =
      selectedEntry g p i (∫ x, A i x ∂(μ i)) :=
  (entryFunctional (g.symm i) (p.symm (g.symm i))).integral_comp_comm (integrable i)

variable [∀ i, SigmaFinite (μ i)]

private theorem term_integrable (g p : Equiv.Perm (Fin n)) :
    Integrable (fun x : ∀ i, X i =>
      ((Equiv.Perm.sign p : ℤ) : ℝ) * ∏ i, selectedEntry g p i (A i (x i))) (Measure.pi μ) :=
  (Integrable.fintype_prod_dep (fun i => slot_integrable μ A integrable g p i)).const_mul _

private theorem selected_det_integrable (g : Equiv.Perm (Fin n)) :
    Integrable (fun x : ∀ i, X i => (selectedRows (fun i => A i (x i)) g).det) (Measure.pi μ) := by
  simp_rw [det_selected_by_slot]
  exact integrable_finsetSum _ (fun p _ => term_integrable μ A integrable g p)

private theorem integral_selected_det (g : Equiv.Perm (Fin n)) :
    (∫ x : ∀ i, X i, (selectedRows (fun i => A i (x i)) g).det ∂(Measure.pi μ)) =
      (selectedRows (fun i => ∫ x, A i x ∂(μ i)) g).det := by
  simp_rw [det_selected_by_slot]
  rw [integral_finsetSum _ (fun p _ => term_integrable μ A integrable g p)]
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_const_mul,
    integral_fintype_prod_eq_prod (fun i x => selectedEntry g p i (A i x))]
  simp_rw [integral_entry μ A integrable g p]

/-- Actual convergence of the signed mixed-discriminant
integrand, without positivity or uniform norm assumptions. -/
theorem integrable_mixed_product :
    Integrable (fun x : ∀ i, X i => mixed (fun i => A i (x i))) (Measure.pi μ) := by
  simp_rw [mixed, unnormalizedMixed_eq_perm_sum]
  exact (integrable_finsetSum _ (fun g _ => selected_det_integrable μ A integrable g)).div_const _

/-- Product Fubini for separately integrable matrix slots of the
actual normalized mixed discriminant. -/
theorem integral_mixed_product :
    (∫ x : ∀ i, X i, mixed (fun i => A i (x i)) ∂(Measure.pi μ)) =
      mixed (fun i => ∫ x, A i x ∂(μ i)) := by
  simp_rw [mixed, unnormalizedMixed_eq_perm_sum]
  rw [integral_div, integral_finsetSum _ (fun g _ => selected_det_integrable μ A integrable g)]
  simp_rw [integral_selected_det μ A integrable]

end Product

/-- The corresponding one-slot identity for iterating Bochner
integrals with all other slots fixed. -/
theorem integral_mixed_update {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A : Fin n → Slot n) (i : Fin n) (f : X → Slot n) (integrable : Integrable f μ) :
    (∫ x, mixed (Function.update A i (f x)) ∂μ) =
      mixed (Function.update A i (∫ x, f x ∂μ)) :=
  ((mixedContinuous n).toContinuousLinearMap A i).integral_comp_comm integrable

end

end KiwiLean.R192.MixedDiscriminantIntegral

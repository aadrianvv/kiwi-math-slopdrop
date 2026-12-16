module

public import KiwiLean.R402.DominantSurfaceAtRoots
public import KiwiLean.R402.FormalHermiteInterpolation

@[expose] public section

/-!
# The actual formal root labels and their degrees

A monic, separable closed factor has exactly its original number
of distinct finite labels. Accounting for those labels with their
original powers gives the finite degree, and the selected/complement
partition preserves the whole derivative sum and multiplicity budget.
-/

set_option autoImplicit false

namespace KiwiLean.R402.DominantLabelPartition

open scoped BigOperators
open Polynomial
open GrassmannianSquareZero GenericChartRoot LocalizedFormalChart ChartFormalRoots
open CoprimeFactorSpecialization
open FormalHermiteInterpolation

noncomputable section

variable {K : Type*} [Field K] [IsAlgClosed K] {J : Type*} [Fintype J]
variable {q : ChartCoeffs K} {base : Chart → K}

omit [Fintype J] in
/-- Each squarefree factor contributes all and only its specialized
roots, without dropping degree since the localized factor is monic. -/
theorem factor_label_card (opened : MvPolynomial.eval base q ≠ 0)
    (F : J → Polynomial (Localization.Away q)) (monic : ∀ j, (F j).Monic)
    (simple : ∀ j, IsCoprime (F j) (F j).derivative) (i : J) :
    Fintype.card ↥(rootsFinset (factorAtBase opened (F i))) = (F i).natDegree := by
  classical
  have sep : (factorAtBase opened (F i)).Separable := by
    change IsCoprime ((F i).map (specializeAt base opened)) ((F i).map (specializeAt base opened)).derivative
    rw [Polynomial.derivative_map]
    exact (simple i).map (Polynomial.mapRingHom (specializeAt base opened))
  rw [Fintype.card_coe]
  unfold rootsFinset
  rw [Multiset.toFinset_card_of_nodup (nodup_roots sep), IsAlgClosed.card_roots_eq_natDegree]
  exact (monic i).natDegree_map _

abbrev LabelsOver (opened : MvPolynomial.eval base q ≠ 0)
    (F : J → Polynomial (Localization.Away q)) (sel : J → Prop) :=
  {i : Label opened F // sel i.1}

def labelsOverSigma (opened : MvPolynomial.eval base q ≠ 0)
    (F : J → Polynomial (Localization.Away q)) (sel : J → Prop) :
    LabelsOver opened F sel ≃ (Σ j : {j : J // sel j}, ↥(rootsFinset (factorAtBase opened (F j.val)))) where
  toFun i := ⟨⟨i.val.1,i.property⟩,i.val.2⟩
  invFun a := ⟨⟨a.1.val,a.2⟩,a.1.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem weighted_label_count (opened : MvPolynomial.eval base q ≠ 0)
    (F : J → Polynomial (Localization.Away q)) (monic : ∀ j, (F j).Monic)
    (simple : ∀ j, IsCoprime (F j) (F j).derivative)
    (sel : J → Prop) [DecidablePred sel] (m : J → ℕ) :
    (∑ i : LabelsOver opened F sel, m i.val.1) =
      ∑ j : {j : J // sel j}, m j.val * (F j.val).natDegree := by
  classical
  let B := fun j : {j : J // sel j} => ↥(rootsFinset (factorAtBase opened (F j.val)))
  calc
    _ = ∑ a : Σ j, B j, m a.1.val :=
      Fintype.sum_equiv (labelsOverSigma opened F sel) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, B, factor_label_card opened F monic simple j.val]
      exact mul_comm _ _

omit [Fintype J] in
/-- A nonconstant selected factor has a closed label; the original
positive-degree condition is not replaced with an assumed root. -/
theorem nonempty_labels_over_of_positive (opened : MvPolynomial.eval base q ≠ 0)
    (F : J → Polynomial (Localization.Away q)) (monic : ∀ j, (F j).Monic)
    (simple : ∀ j, IsCoprime (F j) (F j).derivative)
    (sel : J → Prop) (j : J) (selected : sel j) (positive : 0 < (F j).natDegree) :
    Nonempty (LabelsOver opened F sel) := by
  have cardPos : 0 < Fintype.card ↥(rootsFinset (factorAtBase opened (F j))) := by
    rwa [factor_label_card opened F monic simple j]
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp cardPos
  exact ⟨⟨⟨j,r⟩,selected⟩⟩

omit [IsAlgClosed K] in
/-- Sum over the exact selected and complementary labels rather
than introducing a second label set by cardinality. -/
theorem label_sum_partition {A : Type*} [AddCommMonoid A] (opened : MvPolynomial.eval base q ≠ 0)
    (F : J → Polynomial (Localization.Away q)) (sel : J → Prop) [DecidablePred sel]
    (f : Label opened F → A) :
    (∑ i : Label opened F, f i) =
      (∑ i : LabelsOver opened F sel, f i.val) + ∑ i : LabelsOver opened F (fun j => ¬ sel j), f i.val := by
  classical
  let e := Equiv.sumCompl (fun i : Label opened F => sel i.1)
  have sums : (∑ i : LabelsOver opened F sel ⊕ LabelsOver opened F (fun j => ¬ sel j), f (e i)) =
      ∑ i : Label opened F, f i := Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [← sums, Fintype.sum_sum_type]
  rfl

end

end KiwiLean.R402.DominantLabelPartition

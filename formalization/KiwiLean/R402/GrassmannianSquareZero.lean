module

public import KiwiLean.R402.PolynomialOpenSpan
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# R402 §1: the concrete good pair open in the four-coordinate chart

Two graph planes in a fixed 2+2 splitting have annihilator equations
`w_j - Σ_i X_ji u_i`. Subtract matching equations for X and Y: the
remaining equations on u have matrix Y-X. Thus invertibility of Y-X
gives all four linear coordinates. The same determinant, as a
polynomial in eight independent entries, is nonzero (test X=0,Y=I).
Its product with the two restrictions of any nonzero domain polynomial
is the principal open used in the square-zero proof.

The four coordinates need only surject onto the actual degree-one
piece; the presentation need not have embedding dimension exactly four.
Existence of the underlying rational selection is a separate step.
-/

namespace KiwiLean.R402.GrassmannianSquareZero

open scoped BigOperators
open Module
open KiwiLean.R401.PencilNecessity
open KiwiLean.R402.SquareZeroSpan KiwiLean.R402.PolynomialOpenSpan

noncomputable section

abbrev Chart := Fin 2 × Fin 2
abbrev Coordinates (K : Type*) := Fin 2 ⊕ Fin 2 → K

variable {K : Type*} [Field K]

/-- A point of the affine chart specifies the matrix of a map U → W. -/
def graphMatrix (x : Chart → K) : Matrix (Fin 2) (Fin 2) K :=
  fun j i => x (j,i)

private def firstCoordinates : (Fin 2 → K) →ₗ[K] Coordinates K where
  toFun v := Sum.elim v 0
  map_add' u v := by ext (i|j) <;> simp
  map_smul' c v := by ext (i|j) <;> simp

private def lastCoordinates : (Fin 2 → K) →ₗ[K] Coordinates K where
  toFun v := Sum.elim 0 v
  map_add' u v := by ext (i|j) <;> simp
  map_smul' c v := by ext (i|j) <;> simp

/-- The j-th coordinate vector of the second summand. -/
def unitRow (j : Fin 2) : Fin 2 → K := Pi.single j 1

/-- The two annihilator equations for W = X U, as coefficient vectors. -/
def annihilatorForm (x : Chart → K) (j : Fin 2) : Coordinates K :=
  Sum.elim (fun i => -graphMatrix x j i) (unitRow j)

/-- The equation represented by the coefficient vector really does
vanish at each point of the graph plane. -/
theorem annihilatorForm_vanishes_on_graph (x : Chart → K) (j : Fin 2) (u : Fin 2 → K) :
    (∑ i, annihilatorForm x j (Sum.inl i) * u i) +
      (∑ i, annihilatorForm x j (Sum.inr i) * (graphMatrix x).mulVec u i) = 0 := by
  classical
  rw [show (∑ i, annihilatorForm x j (Sum.inr i) * (graphMatrix x).mulVec u i) =
    (graphMatrix x).mulVec u j by
      change (∑ i, unitRow j i * (graphMatrix x).mulVec u i) = _
      rw [Finset.sum_eq_single j]
      · simp [unitRow]
      · intro i _ h
        rw [unitRow, Pi.single_eq_of_ne h, zero_mul]
      · simp]
  simp only [annihilatorForm, Sum.elim_inl, neg_mul, Finset.sum_neg_distrib,
    Matrix.mulVec, dotProduct, neg_add_cancel]

/-- This span lives in the four coordinates of the presentation, before
passing to potentially dependent degree-one forms in the quotient. -/
def pairSpan (x y : Chart → K) : Submodule K (Coordinates K) :=
  Submodule.span K (Set.range (annihilatorForm x) ∪ Set.range (annihilatorForm y))

theorem pairSpan_top_of_det_ne_zero (x y : Chart → K)
    (transverse : (graphMatrix y - graphMatrix x).det ≠ 0) :
    pairSpan x y = ⊤ := by
  classical
  let D : Matrix (Fin 2) (Fin 2) K := graphMatrix y - graphMatrix x
  let V := pairSpan x y
  have leftMem (j : Fin 2) : annihilatorForm x j ∈ V :=
    Submodule.subset_span (Or.inl ⟨j,rfl⟩)
  have rightMem (j : Fin 2) : annihilatorForm y j ∈ V :=
    Submodule.subset_span (Or.inr ⟨j,rfl⟩)
  have rowMem (j : Fin 2) : firstCoordinates (D.row j) ∈ V := by
    rw [show firstCoordinates (D.row j) = annihilatorForm x j - annihilatorForm y j by
      ext (i|i)
      · change graphMatrix y j i - graphMatrix x j i =
          -graphMatrix x j i - (-graphMatrix y j i)
        ring
      · change 0 = unitRow (K := K) j i - unitRow (K := K) j i
        simp]
    exact V.sub_mem (leftMem j) (rightMem j)
  have rowsFull : Submodule.span K (Set.range D.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank_of_det_ne_zero transverse,
      Module.finrank_fintype_fun_eq_card]
  have firstMem (f : Fin 2 → K) : firstCoordinates f ∈ V := by
    have contained : Submodule.span K (Set.range D.row) ≤ V.comap firstCoordinates :=
      Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact rowMem j)
    exact contained (by rw [rowsFull]; trivial)
  have lastBasisMem (j : Fin 2) : lastCoordinates (unitRow (K := K) j) ∈ V := by
    rw [show lastCoordinates (unitRow (K := K) j) =
        annihilatorForm x j - firstCoordinates (fun i => -graphMatrix x j i) by
      ext (i|i)
      · change 0 = -graphMatrix x j i - (-graphMatrix x j i)
        simp
      · change unitRow (K := K) j i = unitRow (K := K) j i - 0
        simp]
    exact V.sub_mem (leftMem j) (firstMem _)
  have lastMem (f : Fin 2 → K) : lastCoordinates f ∈ V := by
    have contained : Submodule.span K (Set.range (Pi.basisFun K (Fin 2))) ≤
        V.comap lastCoordinates := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      simpa [unitRow] using lastBasisMem j
    exact contained (by rw [Basis.span_eq]; trivial)
  refine eq_top_iff.mpr fun f _ => ?_
  rw [show f = firstCoordinates (f ∘ Sum.inl) + lastCoordinates (f ∘ Sum.inr) by
    ext (i|i)
    · change f (Sum.inl i) = f (Sum.inl i) + 0
      simp
    · change f (Sum.inr i) = 0 + f (Sum.inr i)
      simp]
  exact V.add_mem (firstMem _) (lastMem _)

/-- The actual determinant polynomial of the difference of the two
chart matrices; both sets of entries are independent variables. -/
def transversePolynomial (K : Type*) [Field K] : MvPolynomial (Chart ⊕ Chart) K :=
  let delta : Fin 2 → Fin 2 → MvPolynomial (Chart ⊕ Chart) K :=
    fun j i => MvPolynomial.X (Sum.inr (j,i)) - MvPolynomial.X (Sum.inl (j,i))
  delta 0 0 * delta 1 1 - delta 0 1 * delta 1 0

theorem eval_transversePolynomial (z : Chart ⊕ Chart → K) :
    MvPolynomial.eval z (transversePolynomial K) =
      (graphMatrix (z ∘ Sum.inr) - graphMatrix (z ∘ Sum.inl)).det := by
  simp [transversePolynomial, Matrix.det_fin_two, graphMatrix]

theorem transversePolynomial_ne_zero : transversePolynomial K ≠ 0 := by
  intro h
  let x : Chart → K := 0
  let y : Chart → K := fun ij => (1 : Matrix (Fin 2) (Fin 2) K) ij.1 ij.2
  have eval := eval_transversePolynomial (Sum.elim x y)
  rw [h,map_zero] at eval
  change 0 = (((1 : Matrix (Fin 2) (Fin 2) K) - 0)).det at eval
  rw [sub_zero, Matrix.det_one] at eval
  exact zero_ne_one eval

/-- The common domain open in the two variables, intersected with the
actual matrix-transversality open. -/
def goodPairPolynomial (q : MvPolynomial Chart K) : MvPolynomial (Chart ⊕ Chart) K :=
  transversePolynomial K * MvPolynomial.rename Sum.inl q * MvPolynomial.rename Sum.inr q

theorem goodPairPolynomial_ne_zero {q : MvPolynomial Chart K} (nonzero : q ≠ 0) :
    goodPairPolynomial q ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero transversePolynomial_ne_zero
    (fun h => nonzero ((MvPolynomial.rename_eq_zero_iff_of_injective q Sum.inl_injective).mp h)))
    (fun h => nonzero ((MvPolynomial.rename_eq_zero_iff_of_injective q Sum.inr_injective).mp h))

theorem goodPair_of_eval_ne_zero {q : MvPolynomial Chart K} {z : Chart ⊕ Chart → K}
    (h : MvPolynomial.eval z (goodPairPolynomial q) ≠ 0) :
    MvPolynomial.eval (z ∘ Sum.inl) q ≠ 0 ∧ MvPolynomial.eval (z ∘ Sum.inr) q ≠ 0 ∧
      pairSpan (z ∘ Sum.inl) (z ∘ Sum.inr) = ⊤ := by
  rw [goodPairPolynomial, map_mul, map_mul, MvPolynomial.eval_rename,
    MvPolynomial.eval_rename, eval_transversePolynomial, mul_ne_zero_iff, mul_ne_zero_iff] at h
  exact ⟨h.1.2,h.2,pairSpan_top_of_det_ne_zero _ _ h.1.1⟩

variable {A ι : Type*} [CommRing A] [Algebra K A] [Fintype ι]

/-- The square-zero span on a genuine affine chart, given the selected
family on one domain principal open. There is no abstract transversality
premise: the explicit polynomial above supplies the good pairs. -/
theorem span_squareZero_of_chart_selection [Infinite K] {d s : ℕ}
    (S : GradedSource K A d) (below : s+s < d)
    (forms : Coordinates K →ₗ[K] A) (formsRange : LinearMap.range forms = S.piece 1)
    (e : Basis ι K A) (P : ι → MvPolynomial Chart K)
    (q : MvPolynomial Chart K) (nonzero : q ≠ 0)
    (v : (Chart → K) → A) (scale : (Chart → K) → K)
    (rep : ∀ x, MvPolynomial.eval x q ≠ 0 → v x = scale x • evaluatedVector e P x)
    (scaleNe : ∀ x, MvPolynomial.eval x q ≠ 0 → scale x ≠ 0)
    (degree : ∀ x, MvPolynomial.eval x q ≠ 0 → v x ∈ S.piece s)
    (kill : ∀ x, MvPolynomial.eval x q ≠ 0 → ∀ j,
      forms (annihilatorForm x j) ∈ linearKillers S (v x)) :
    Submodule.span K (v '' {x | MvPolynomial.eval x q ≠ 0}) *
      Submodule.span K (v '' {x | MvPolynomial.eval x q ≠ 0}) = ⊥ := by
  apply span_squareZero_of_spanning_on_open S below e P (goodPairPolynomial q)
    (goodPairPolynomial_ne_zero nonzero) _ v scale rep degree
  intro z good
  obtain ⟨hL,hR,span⟩ := goodPair_of_eval_ne_zero good
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  refine ⟨hL,hR,scaleNe x hL,scaleNe y hR,?_⟩
  change S.piece 1 ≤ linearKillers S (v x) ⊔ linearKillers S (v y)
  have contained : pairSpan x y ≤
      (linearKillers S (v x) ⊔ linearKillers S (v y)).comap forms := by
    apply Submodule.span_le.mpr
    intro w hw
    rcases hw with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact (le_sup_left : linearKillers S (v x) ≤ _) (kill x hL j)
    · exact (le_sup_right : linearKillers S (v y) ≤ _) (kill y hR j)
  intro a ha
  rw [← formsRange] at ha
  obtain ⟨w,rfl⟩ := ha
  exact contained (by rw [span]; trivial)

end

end KiwiLean.R402.GrassmannianSquareZero

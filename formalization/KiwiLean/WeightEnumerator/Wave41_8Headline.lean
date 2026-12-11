import KiwiLean.WeightEnumerator.Wave41_8Membership
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace KiwiLean.Wave41_8
open scoped BigOperators Matrix Classical
noncomputable section

variable {A B U V : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable (F : U → Clause A) (G : V → Clause B)

abbrev compareRows := Rows (SelVars A B) (SelClauses A B U V)
abbrev compareCols := Columns (SelVars A B) (selWidth F G)

def comparisonMatrix (b : Bool) : Matrix (compareRows (A:=A) (B:=B) (U:=U) (V:=V)) (compareCols F G) Bit :=
  binaryMatrix (selWidth F G) (fun j => (selected F G j).vars)
    (fun j => (selected F G j).forbidden) (.inl ()) b

theorem comparisonMatrix_range (b : Bool) :
    (comparisonMatrix F G b).vecMulLinear.range=(comparisonGenerator F G b).range := by
  ext c
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨unpack m,?_⟩
    rw [Matrix.vecMulLinear_apply,comparisonMatrix,binaryMatrix_vecMul] at hm
    exact hm
  · rintro ⟨⟨z,x,y⟩,hm⟩
    let m : compareRows (A:=A) (B:=B) (U:=U) (V:=V) → Bit :=
      Sum.elim (fun _ => z) (Sum.elim x y)
    refine ⟨m,?_⟩
    rw [Matrix.vecMulLinear_apply,comparisonMatrix,binaryMatrix_vecMul]
    exact hm

theorem comparisonMatrix_full_row_rank (b : Bool) :
    LinearIndependent Bit (comparisonMatrix F G b).row :=
  Matrix.vecMul_injective_iff.mp (binaryMatrix_full_rank ..)

theorem comparisonMatrix_agree_except_one (r : compareRows (A:=A) (B:=B) (U:=U) (V:=V))
    (c : compareCols F G) (hc : c ≠ .inr (.inr ())) :
    comparisonMatrix F G false r c = comparisonMatrix F G true r c :=
  binaryMatrix_columns_agree _ _ _ _ r c hc

theorem comparisonMatrix_differ_at_last :
    comparisonMatrix F G false (.inl ()) (.inr (.inr ())) ≠
      comparisonMatrix F G true (.inl ()) (.inr (.inr ())) := binaryMatrix_last_column_differs (selWidth F G) (fun j => (selected F G j).vars)
        (fun j => (selected F G j).forbidden) (.inl ())

omit [DecidableEq A] [DecidableEq B] [DecidableEq U] [DecidableEq V] in
theorem codePolynomial_map (C : Submodule Bit (Mask (compareCols F G))) :
    (codePolynomial C).map (Nat.castRingHom ℤ)=∑ c : C,(Polynomial.X : Polynomial ℤ)^(weight c.val) := by
  classical
  unfold codePolynomial
  simp [Polynomial.map_sum]

theorem comparePoly_as_enumerator (b : Bool) :
    (codePolynomial (comparisonMatrix F G b).vecMulLinear.range).map (Nat.castRingHom ℤ)=
      comparisonEnumerator F G b (Polynomial.X : Polynomial ℤ) := by
  rw [comparisonMatrix_range,codePolynomial_map F G]
  unfold comparisonEnumerator rangeEnumerator comparisonGenerator
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)

theorem compareEval_as_enumerator (b : Bool) (x : ℕ) :
    (((codePolynomial (comparisonMatrix F G b).vecMulLinear.range).eval x : ℕ):ℤ)=
      comparisonEnumerator F G b (x:ℤ) := by
  classical
  rw [comparisonMatrix_range]
  unfold comparisonEnumerator rangeEnumerator comparisonGenerator
  unfold codePolynomial
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_pow,Polynomial.eval_X,
    Nat.cast_sum,Nat.cast_pow]
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)

/-- The actual two equal-length full-row-rank binary generator matrices yield
polynomial equality and evaluation-at-two equality exactly when the two CNF
solution counts agree. They differ in precisely the last column. This is
the mathematical reduction, not a Turing-machine complexity-class theorem. -/
theorem one_column_reduction :
    (codePolynomial (comparisonMatrix F G false).vecMulLinear.range=
      codePolynomial (comparisonMatrix F G true).vecMulLinear.range ↔ satCount F=satCount G) ∧
    ((codePolynomial (comparisonMatrix F G false).vecMulLinear.range).eval 2=
      (codePolynomial (comparisonMatrix F G true).vecMulLinear.range).eval 2 ↔ satCount F=satCount G) ∧
    (∀ b,LinearIndependent Bit (comparisonMatrix F G b).row) ∧
    (∀ c, c ≠ (.inr (.inr ()) : compareCols F G) → ∀ r,
      comparisonMatrix F G false r c=comparisonMatrix F G true r c) ∧
    (comparisonMatrix F G false (.inl ()) (.inr (.inr ())) ≠
      comparisonMatrix F G true (.inl ()) (.inr (.inr ()))) := by
  refine ⟨?_,?_,comparisonMatrix_full_row_rank F G,
    fun c hc r => comparisonMatrix_agree_except_one F G r c hc,comparisonMatrix_differ_at_last F G⟩
  · have H := equal_polynomials_iff F G
    rw [←comparePoly_as_enumerator F G false,←comparePoly_as_enumerator F G true] at H
    exact (Polynomial.map_injective (Nat.castRingHom ℤ) (Nat.cast_injective (R:=ℤ))).eq_iff.symm.trans H
  · have H := equal_at_two_iff F G
    rw [show (2:ℤ)=((2:ℕ):ℤ) by rfl,←compareEval_as_enumerator F G false 2,←compareEval_as_enumerator F G true 2] at H
    exact (by exact_mod_cast H)

#print axioms one_column_reduction
end
end KiwiLean.Wave41_8

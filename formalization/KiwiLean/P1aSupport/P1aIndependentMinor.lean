module

public import KiwiLean.P1aSupport.P1aMinorChart
public import KiwiLean.P1aSupport.P1aPositiveCircuits
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

namespace KiwiLean.P1a
open Set Matrix
open scoped BigOperators

theorem independent_rows_have_invertible_chart {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]
    (rows : J→I→ℝ) (hi : LinearIndependent ℝ rows) :
    ∃ cols : J→I, (chartBlock cols rows).det≠0 := by
  classical
  let A : Matrix J I ℝ := rows
  have hRank : A.rank=Fintype.card J := LinearIndependent.rank_matrix (show LinearIndependent ℝ A.row from hi)
  have he : Module.finrank ℝ (Submodule.span ℝ (Set.range A.col)) = Fintype.card J :=
    A.rank_eq_finrank_span_cols.symm.trans hRank
  obtain ⟨f,hf,_,hiF⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (range A.col)
  choose g hg using hf
  let e : J ≃ Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range A.col))) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,he])
  let cols := g ∘ e
  have hCols : (chartBlock cols rows).col = f ∘ e := by
    funext j
    exact hg (e j)
  have hInj := Matrix.mulVec_injective_iff.mpr (show LinearIndependent ℝ (chartBlock cols rows).col by
    rw [hCols]; exact hiF.comp e e.injective)
  refine ⟨cols,?_⟩
  intro hd
  obtain ⟨q,hq,hq0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  exact hq (hInj (hq0.trans (Matrix.mulVec_zero _).symm))

theorem drop_row_independent {J E : Type*} [Fintype J] [DecidableEq J]
    [AddCommGroup E] [Module ℝ E]
    (rows : J→E) (w : J→ℝ) (j₀ : J)
    (hi : AffineIndependent ℝ rows) (hw : ∑ j,w j=1) (hrel : ∑ j,w j • rows j=0)
    (h0 : w j₀≠0) : LinearIndependent ℝ (fun j : {i : J // i≠j₀} => rows j.val) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro q hq j
  let e := Equiv.optionSubtypeNe j₀
  let Q : Option {i : J // i≠j₀} → ℝ := fun q' => q'.elim 0 q
  let v : J→ℝ := Q ∘ e.symm
  have he0 : e none=j₀ := by simp [e,Equiv.optionSubtypeNe]
  have he1 (i : {i : J // i≠j₀}) : e (some i)=i.val := by simp [e,Equiv.optionSubtypeNe]
  have hv : ∑ i,v i • rows i=0 := by
    rw [←e.sum_comp (fun i => v i • rows i),Fintype.sum_option]
    simp only [v,Function.comp_apply,Equiv.symm_apply_apply,Q,Option.elim_none,Option.elim_some,
      zero_smul,zero_add]
    simp_rw [he1]
    exact hq
  have hV0 : v j₀=0 := by rw [←he0]; simp [v,Q]
  have H := proportional_relation_on_positive_circuit rows w hi hw hrel v hv
  have hsum : ∑ i,v i=0 := (mul_eq_zero.mp ((H j₀).symm.trans hV0)).resolve_right h0
  have hh (i : J) : v i=0 := by rw [H,hsum,zero_mul]
  have hz := hh (e (some j))
  simpa [v,Q] using hz

#print axioms independent_rows_have_invertible_chart
#print axioms drop_row_independent
end KiwiLean.P1a

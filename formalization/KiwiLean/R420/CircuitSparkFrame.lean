import KiwiLean.R420.CircuitWallFeasibility
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A full-spark matrix gives a genuine simultaneous interpolation row
for every d-subset and every ambient right-hand side. -/
noncomputable section
namespace KiwiLean.R420.DualPivot
open Module Matrix
set_option autoImplicit false
variable {V : Type*} [Fintype V] {d : ℕ}

def RowFrame.ofFullSpark (θ : Fin d→V→ℝ) (dim : finrank ℝ (Submodule.span ℝ (Set.range θ))=d)
    (spark : ∀ f : Fin d↪V,(((Matrix.of θ).submatrix id f).transpose).det≠0) :
    RowFrame (Submodule.span ℝ (Set.range θ)) d := by
  classical
  apply RowFrame.ofGeneric dim
  intro F t
  let e : ↥F.val ≃ Fin d := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,F.property])
  let f : Fin d↪V := e.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let M := ((Matrix.of θ).submatrix id f).transpose
  have sur : Function.Surjective M.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (spark f)))
  obtain ⟨x,hx⟩ := sur (t∘f)
  let y := ∑i, x i • θ i
  have ym : y ∈ Submodule.span ℝ (Set.range θ) := Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  refine ⟨⟨y,ym⟩,?_⟩
  intro j hj
  let k := e (⟨j,hj⟩ : F.val)
  have read : f k=j := congrArg Subtype.val (e.symm_apply_apply ⟨j,hj⟩)
  have q := congrFun hx k
  change (∑i,θ i (f k)*x i)=t (f k) at q
  rw [read] at q
  simpa only [y,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using q

#print axioms RowFrame.ofFullSpark
end KiwiLean.R420.DualPivot

/-
Adapted from OpenAI's OAI/RepresentationTheory/UniversalSquare/Contraction/ContractionNecessary.lean
at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache-2.0). Only the elementary
polytabloid action and spanning statements are needed here. License:
formalization/optional/s0047-split-square/LICENSE-openai-math.
-/
import OAI.RepresentationTheory.UniversalSquare.Contraction.SquareDetection
namespace KiwiLean.S0047.Contraction
noncomputable section
open OAI.Saxl
open scoped TensorProduct
lemma polytabloid_action {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ)
    (g : Equiv.Perm (Fin n)) :
    polytabloid (g.symm.trans t) = wordRep n (μ.colLen 0) g (polytabloid t) := by
  rw [polytabloid_move t (g.symm.trans t)]
  have he : tableauMove t (g.symm.trans t) = g := by
    ext i
    simp [tableauMove]
  rw [he]

lemma spechtTensor_linear_ext {n : ℕ} {α β : YoungDiagram}
    (a : Tableau n α) (b : Tableau n β) {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (R : WordSpace n (α.colLen 0 * β.colLen 0) →ₗ[ℂ] Z)
    (h : ∀ (a' : Tableau n α) (b' : Tableau n β),
      R (wordTensor _ _ _ (polytabloid a' ⊗ₜ[ℂ] polytabloid b')) = 0)
    (z : Specht a ⊗[ℂ] Specht b) : R (spechtTensorMap a b z) = 0 := by
  have aux (x : WordSpace n (α.colLen 0)) (hx : x ∈ spechtSub a)
      (y : WordSpace n (β.colLen 0)) (hy : y ∈ spechtSub b) :
      R (wordTensor _ _ _ (x ⊗ₜ[ℂ] y)) = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨k,rfl⟩ := hy
        dsimp only
        rw [←polytabloid_action,←polytabloid_action]
        exact h _ _
      | zero => simp
      | add y w hy hw ihy ihw => simp only [TensorProduct.tmul_add,map_add,ihy,ihw,add_zero]
      | smul c y hy ih => simp only [TensorProduct.tmul_smul,map_smul,ih,smul_zero]
    | zero => simp
    | add x w hx hw ihx ihw => simp only [TensorProduct.add_tmul,map_add,ihx,ihw,add_zero]
    | smul c x hx ih => simp only [TensorProduct.smul_tmul,TensorProduct.tmul_smul,map_smul,ih,smul_zero]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy,add_zero]
  | tmul x y =>
    unfold spechtTensorMap
    change R (wordTensor _ _ _ (x.val ⊗ₜ[ℂ] y.val)) = 0
    exact aux x.val x.property y.val y.property
end
end KiwiLean.S0047.Contraction

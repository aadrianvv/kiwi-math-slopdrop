import KiwiLean.FeigenbaumLimit.Wave11FInterlace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

namespace KiwiLean.Wave11F
open Matrix Polynomial
open scoped Matrix BigOperators
noncomputable section

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def eigCount (A : Matrix V V ℝ) (t : ℝ) : ℕ := (A.charpoly.roots.filter (·≤t)).card

theorem eigCount_eq_low {A : Matrix V V ℝ} (hA : A.IsHermitian) (t : ℝ) :
    eigCount A t=Fintype.card (Low hA t) := by
  classical
  unfold eigCount
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp only [Function.comp_def,RCLike.ofReal_real_eq_id,id_eq,Multiset.filter_map,Multiset.card_map]
  rw [Fintype.card_subtype]
  rfl

theorem eigCount_reindex (A : Matrix V V ℝ) (e : W ≃ V) (t : ℝ) :
    eigCount (A.submatrix e e) t=eigCount A t := by
  unfold eigCount
  exact congrArg (fun q : ℝ[X] => (q.roots.filter (·≤t)).card) (Matrix.charpoly_reindex e.symm A)

theorem eigCount_blocks (A : Matrix V V ℝ) (B : Matrix W W ℝ) (t : ℝ) :
    eigCount (fromBlocks A 0 0 B) t=eigCount A t+eigCount B t := by
  unfold eigCount
  rw [Matrix.charpoly_fromBlocks_zero₁₂,Polynomial.roots_mul
      (mul_ne_zero A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero),Multiset.filter_add,Multiset.card_add]

theorem eigCount_principal {A : Matrix V V ℝ} (hA : A.IsHermitian) (p : V → Prop) [DecidablePred p]
    (t : ℝ) :
    let B := A.submatrix (Subtype.val : {v // p v} → V) Subtype.val
    eigCount B t≤eigCount A t ∧ eigCount A t≤eigCount B t+Fintype.card {v // ¬p v} := by
  dsimp only
  rw [eigCount_eq_low hA,eigCount_eq_low (submatrix_hermitian p hA)]
  exact ⟨principal_count_le hA t p,principal_count_upper hA t p⟩

#print axioms eigCount_principal
end
end KiwiLean.Wave11F

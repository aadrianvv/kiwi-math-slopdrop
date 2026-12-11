import KiwiLean.PermutationCompression.Wave42_6BlockFrame
import KiwiLean.PermutationCompression.Wave42_6Lower
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace KiwiLean.Wave42_6
open scoped BigOperators RealInnerProductSpace
variable {α : Type*} [Fintype α] [DecidableEq α] {p h : ℕ}

local notation "E" => EuclideanSpace ℝ α
local notation "T" => Fin p × Fin h × Bool

def onesVector : E := WithLp.toLp 2 (fun _ : α => 1)

noncomputable def blockSpace (e : T ↪ α) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range (blockVector e))

theorem blockSpace_dim (e : T ↪ α) (hh : 0<h) :
    Module.finrank ℝ (blockSpace e) = p := by
  rw [blockSpace,finrank_span_eq_card (blockVector_orthonormal e hh).linearIndependent,Fintype.card_fin]

theorem blockSpace_centered (e : T ↪ α) :
    blockSpace e ≤ (ℝ ∙ (onesVector : E))ᗮ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜:=ℝ)
    (u:=(onesVector : E)) (v:=blockVector e i)).mpr
  rw [PiLp.inner_apply]
  simpa [Real.inner_apply,onesVector] using blockVector_sum_zero e i

theorem blockSpace_has_witness (e : T ↪ α) (hh : 0<h) (a : α) (ha : a∈blockSupport e) :
    ∃ w ∈ blockSpace e, ‖w‖=1 ∧ |w a|=1/Real.sqrt (2*h : ℝ) ∧
      ∀ j∉blockSupport e, w j=0 := by
  obtain ⟨⟨i,j,b⟩,_,rfl⟩ := Finset.mem_map.mp ha
  refine ⟨blockVector e i, Submodule.subset_span (Set.mem_range_self i),
    (blockVector_orthonormal e hh).norm_eq_one i, ?_, ?_⟩
  · rw [blockVector_at]
    have H : 0 ≤ Real.sqrt (2*h : ℝ) := Real.sqrt_nonneg _
    cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false,neg_div,abs_neg,abs_div,abs_one,abs_of_nonneg H]
  · exact fun _ h => blockVector_outside e i h

theorem sparse_compression_lower (hd : 64 ≤ Fintype.card α) (hp : 0 < p)
    (hsmall : (p : ℝ) ≤ Real.sqrt (Fintype.card α)/4) :
    ∃ V : Submodule ℝ E, Module.finrank ℝ V=p ∧ V≤(ℝ ∙ (onesVector : E))ᗮ ∧
      (p : ℝ)/(16*Real.sqrt (Fintype.card α)) ≤ permMean (fun σ => ‖compression V σ‖) := by
  obtain ⟨h,hh,hq,hlo,hhi,hratio⟩ := exists_sparse_support_size hd hp hsmall
  obtain ⟨e⟩ : Nonempty (Fin p × Fin h × Bool ↪ α) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_assoc,mul_comm 2] using hq)
  refine ⟨blockSpace e,blockSpace_dim e hh,blockSpace_centered e,?_⟩
  have B := compressionMean_sparse (V:=blockSpace e) (s:=blockSupport e)
    (m:=(2*h : ℝ)) (by exact_mod_cast (show 0<2*h by omega)) (by omega)
    (by simpa [blockSupport_card] using hlo)
    (by simpa [blockSupport_card] using hhi) (blockSpace_has_witness e hh)
  have C := mul_le_mul_of_nonneg_left hratio (show (0:ℝ) ≤ 1/32 by norm_num)
  calc
    _ = (1/32)*(2*(p : ℝ)/Real.sqrt (Fintype.card α)) := by ring
    _ ≤ (1/32)*(1/(2*h : ℝ)) := C
    _ = 1/(32*(2*h : ℝ)) := by ring
    _ ≤ _ := B

#print axioms sparse_compression_lower
end KiwiLean.Wave42_6

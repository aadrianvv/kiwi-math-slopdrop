import KiwiLean.PermutationCompression.Wave42_6Matrix

namespace KiwiLean.Wave42_6
open scoped BigOperators RealInnerProductSpace Matrix.Norms.L2Operator
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ α

omit [DecidableEq α] in
theorem frame_orthonormal {V : Submodule ℝ E} (b : OrthonormalBasis ι ℝ V) :
    Matrix.transpose (frameMatrix b) * frameMatrix b = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [Matrix.transpose_apply,frameMatrix]
  have H := (orthonormal_iff_ite.mp b.orthonormal) i j
  change ⟪((b i : V):E),((b j : V):E)⟫ = _ at H
  simpa [PiLp.inner_apply,Real.inner_apply,mul_comm] using H

omit [DecidableEq α] [DecidableEq ι] in
theorem frame_centered {V : Submodule ℝ E} (b : OrthonormalBasis ι ℝ V)
    (h : V≤(ℝ ∙ (onesVector : E))ᗮ) (i : ι) :
    ∑ k : α,frameMatrix b k i=0 := centered_sum_zero h (b i)

omit [DecidableEq α] [DecidableEq ι] in
theorem frame_finrank {V : Submodule ℝ E} (b : OrthonormalBasis ι ℝ V) :
    Module.finrank ℝ V = Fintype.card ι := Module.finrank_eq_card_basis b.toBasis

omit [DecidableEq α] in
theorem exists_frame_of_matrix (A : Matrix α ι ℝ)
    (ho : Matrix.transpose A * A = 1) (hm : ∀ i : ι, ∑ k : α,A k i = 0) :
    ∃ (V : Submodule ℝ E) (b : OrthonormalBasis ι ℝ V),
      V≤(ℝ ∙ (onesVector : E))ᗮ ∧ frameMatrix b=A := by
  let c : ι → E := fun i => WithLp.toLp 2 (fun k : α => A k i)
  have hc : Orthonormal ℝ c := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [PiLp.inner_apply]
    have H := congrArg (fun M : Matrix ι ι ℝ => M i j) ho
    simpa [c,Real.inner_apply,Matrix.mul_apply,Matrix.one_apply,mul_comm] using H
  let V := Submodule.span ℝ (Set.range c)
  let B : Module.Basis ι ℝ V := Module.Basis.span hc.linearIndependent
  have H : Orthonormal ℝ B := by
    convert! orthonormal_span hc
    rename_i i
    exact congrArg Subtype.val (Module.Basis.span_apply hc.linearIndependent i)
  let b := B.toOrthonormalBasis H
  refine ⟨V,b,?_,?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜:=ℝ)
      (u:=(onesVector : E)) (v:=c i)).mpr
    simpa [PiLp.inner_apply,onesVector,c] using hm i
  · ext k i
    change ((b i : V):E) k=A k i
    have Hc : ((b i : V):E)=c i := by
      change ((B.toOrthonormalBasis H i : V):E)=c i
      rw [Module.Basis.coe_toOrthonormalBasis,Module.Basis.span_apply]
    rw [Hc]

#print axioms exists_frame_of_matrix
end KiwiLean.Wave42_6

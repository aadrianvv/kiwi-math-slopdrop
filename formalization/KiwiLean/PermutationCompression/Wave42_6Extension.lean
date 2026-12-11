import KiwiLean.PermutationCompression.Wave42_6Upper
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace KiwiLean.Wave42_6

theorem exists_dim_extension {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    {W : Submodule ℝ E} (U : Submodule ℝ E) (hUW : U≤W) (n : ℕ)
    (hn : Module.finrank ℝ U+n≤Module.finrank ℝ W) :
    ∃ V : Submodule ℝ E, U≤V ∧ V≤W ∧ Module.finrank ℝ V=Module.finrank ℝ U+n := by
  induction n generalizing U with
  | zero => exact ⟨U,le_rfl,hUW,by simp⟩
  | succ n ih =>
    have Hlt : Module.finrank ℝ U<Module.finrank ℝ W := by omega
    have Hnot : ¬ W≤U := by
      intro H
      exact (not_le_of_gt Hlt) (Submodule.finrank_mono H)
    obtain ⟨x,hxW,hxU⟩ : ∃ x∈W,x∉U := by
      by_contra! h
      exact Hnot h
    let U' := U ⊔ Submodule.span ℝ {x}
    have HU' : U'≤W := sup_le hUW (Submodule.span_le.mpr (by simp [hxW]))
    have HD : Module.finrank ℝ U'=Module.finrank ℝ U+1 := Submodule.finrank_sup_span_singleton hxU
    obtain ⟨V,hV1,hV2,hV3⟩ := ih U' HU' (by omega)
    exact ⟨V,le_sup_left.trans hV1,hV2,by omega⟩

variable {α : Type*} [Fintype α]
local notation "E" => EuclideanSpace ℝ α

theorem compressionSize_mono {V W : Submodule ℝ E} (h : V≤W) (p : Equiv.Perm α) :
    compressionSize V p≤compressionSize W p := by
  apply Real.sSup_le
  · rintro z ⟨x,hx,y,hy,hxn,hyn,rfl⟩
    exact inner_le_compressionSize p (h hx) (h hy) hxn hyn
  · exact compressionSize_nonneg W p

theorem compressionMean_mono [DecidableEq α] {V W : Submodule ℝ E} (h : V≤W) :
    permMean (fun p => ‖compression V p‖) ≤ permMean (fun p => ‖compression W p‖) := by
  simp_rw [← compressionSize_eq_norm]
  exact permMean_mono (compressionSize_mono h)

#print axioms exists_dim_extension
end KiwiLean.Wave42_6

import KiwiLean.PermutationCompression.Wave42_6Compression
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.LinearMap

namespace KiwiLean.Wave42_6
open scoped RealInnerProductSpace

variable {α : Type*} [Fintype α]
local notation "E" => EuclideanSpace ℝ α

noncomputable def compression (V : Submodule ℝ E) (p : Equiv.Perm α) : V →L[ℝ] V :=
  V.orthogonalProjectionOnto.comp ((permCoord p).toContinuousLinearEquiv.toContinuousLinearMap.comp V.subtypeL)

theorem compression_inner (V : Submodule ℝ E) (p : Equiv.Perm α) (y x : V) :
    ⟪compression V p y,x⟫ = ⟪(x:E),permCoord p (y:E)⟫ := by
  change ⟪V.orthogonalProjectionOnto (permCoord p (y:E)),x⟫ = _
  rw [V.inner_orthogonalProjectionOnto_eq_of_mem_right,real_inner_comm]

theorem compressionSize_nonneg (V : Submodule ℝ E) (p : Equiv.Perm α) :
    0 ≤ compressionSize V p := by
  by_cases H : (compressionValues V p).Nonempty
  · obtain ⟨z,hz⟩ := H
    have HZ := le_csSup ⟨1,compressionValues_le_one V p⟩ hz
    obtain ⟨x,_,y,_,_,_,rfl⟩ := hz
    exact (abs_nonneg _).trans HZ
  · rw [compressionSize,Set.not_nonempty_iff_eq_empty.mp H,Real.sSup_empty]

theorem compressionSize_eq_norm (V : Submodule ℝ E) (p : Equiv.Perm α) :
    compressionSize V p = ‖compression V p‖ := by
  apply le_antisymm
  · apply Real.sSup_le
    · rintro z ⟨x,hx,y,hy,hxn,hyn,rfl⟩
      let xV : V := ⟨x,hx⟩
      let yV : V := ⟨y,hy⟩
      rw [← compression_inner V p yV xV]
      calc
        _ ≤ ‖compression V p yV‖*‖xV‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖compression V p‖ := by
          have Hx : ‖xV‖=1 := hxn
          have Hy : ‖yV‖=1 := hyn
          simpa [Hx,Hy] using (compression V p).le_opNorm yV
    · positivity
  · apply ContinuousLinearMap.opNorm_le_of_re_inner_le (compressionSize_nonneg V p)
    intro y x hy hx
    change ⟪compression V p y,x⟫ ≤ _
    rw [compression_inner]
    exact (le_abs_self _).trans (inner_le_compressionSize p x.prop y.prop hx hy)

#print axioms compressionSize_eq_norm
end KiwiLean.Wave42_6

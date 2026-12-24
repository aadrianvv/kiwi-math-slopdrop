import KiwiLean.R403LineAxis
import KiwiLean.R403TiltedWalls

/-! # The retained walls span the full normal plane with the first normal

All character directions are unit lines in exactly the plane used by
the relative trace. Membership in either fixed character cut is expressed
by one adjoint coordinate, independent of the tangential variable.
-/

set_option autoImplicit false

open Set Module
noncomputable section
namespace KiwiLean.R403.Slab

open RidgeChart

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E →L[ℝ] ℝ} (S : Slab E f.ker ι)
    (l : f.ker →L[ℝ] ℝ)

omit [FiniteDimensional ℝ E] in
theorem height_ne : S.height ≠ 0 := by
  obtain ⟨x,hx⟩ := S.inward
  intro he
  rw [he,zero_apply] at hx
  exact lt_irrefl _ hx

omit [FiniteDimensional ℝ E] in
theorem wall_ne (i : ι) : S.wall i ≠ 0 := by
  obtain ⟨x,hx⟩ := S.transverse i
  intro he
  exact hx (by rw [he]; rfl)

theorem first_range (hS : S.tangent = f.ker.subtypeL) (t : ℝ) :
    axis S.height t ∈ range (N f l) := by
  apply axis_range
  intro x
  have he := S.parallel (x : f.ker)
  rw [hS] at he
  exact he

theorem other_range (hS : S.tangent = f.ker.subtypeL) {i : ι} (hi : S.tilted l i) (t : ℝ) :
    axis (S.wall i) t ∈ range (N f l) := by
  apply axis_range
  intro x
  have he := hi x
  rw [hS] at he
  exact he

theorem span_axes (hf : f ≠ 0) (hl : l ≠ 0)
    (hS : S.tangent = f.ker.subtypeL) {i : ι} (hi : S.tilted l i) (g : G f l) :
    ∃ s t : ℝ, N f l g = axis S.height s + axis (S.wall i) t := by
  apply lines_span hf hl (S.first_range l hS) (S.other_range l hS hi)
  · intro h
    have e := axis_norm S.height_ne 1
    simp [h] at e
  intro r hr
  obtain ⟨x,hx⟩ := S.transverse i
  have hy := congrArg (fun y => inner ℝ y (S.tangent x)) hr
  rw [real_inner_smul_left,axis_pairing,axis_pairing,S.parallel,
    zero_div,mul_zero,mul_zero,one_mul] at hy
  exact div_ne_zero hx (norm_ne_zero_iff.mpr (dual_ne (S.wall_ne i))) hy.symm

theorem axis_tangent (h : E →L[ℝ] ℝ)
    (hz : ∀ s : l.ker, h (S.tangent s) = 0) (t : ℝ) (s : l.ker) :
    inner ℝ (axis h t) (S.tangent s) = 0 := by
  rw [axis_pairing,hz,zero_div,mul_zero]

theorem fibre_plane {i : ι} (hi : S.tilted l i) (s : l.ker) :
    fibreCut (S.tangent s) (S.plane i) =
      {θ | (axis (S.wall i)).adjoint θ = S.cap i / ‖dual (S.wall i)‖} := by
  ext θ
  change S.wall i (S.tangent s+θ) = S.cap i ↔ _
  rw [mem_ofPred_eq,axis_iff (S.wall_ne i),map_add,hi s,zero_add]

theorem fibre_front_band (hS : S.tangent = f.ker.subtypeL)
    (B : Set l.ker) (s : l.ker) :
    fibreCut (S.tangent s) {z | S.height z = S.width ∧ (L f l) z ∈ B} =
      translatedBand (axis S.height).adjoint (L f l) (S.width / ‖dual S.height‖) B s := by
  ext θ
  change (S.height (S.tangent s+θ) = S.width ∧ (L f l) (S.tangent s+θ) ∈ B) ↔
    (axis S.height).adjoint θ = S.width / ‖dual S.height‖ ∧ s + (L f l) θ ∈ B
  have he : S.tangent s = J f l s := by rw [hS]; rfl
  rw [map_add,S.parallel,zero_add,map_add,he,project_J,axis_iff S.height_ne]

end KiwiLean.R403.Slab

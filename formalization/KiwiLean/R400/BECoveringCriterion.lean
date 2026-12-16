import KiwiLean.R400.BESymmetricTile
import KiwiLean.R400.BESectionRegular

/-!
# A holomorphic realization of the doubled BE tile is an actual covering

The existence of a continuous inverse section through every preimage
is proved by folding sheets of lambda, not by a local invertibility
hypothesis. It implies unramifiedness by removability, and the same
uniform sections then give evenly covered neighborhoods.
-/

namespace KiwiLean.R400.BECoveringCriterion

open Set Metric Function Filter
open scoped Topology
open BESymmetricTile BESectionRegular LambdaCompactReduction ThetaLambdaCovering
open CoveringFromCompactDeck

variable {D : Set ℂ} {f g : ℂ → ℂ}

/-- The restriction p is the given map, not an auxiliary lift. -/
theorem covering (coord : Coordinates D f g) (op : IsOpen D)
    (analytic : AnalyticOnNhd ℂ f D) (p : D → PuncturedPlane)
    (read : ∀ z : D, (p z : ℂ) = f z) : IsCoveringMap p := by
  classical
  have loc : IsLocalHomeomorphOn f D := by
    intro x hx
    have avoids : f x ≠ 0 ∧ f x ≠ 1 := by
      rw [← read ⟨x,hx⟩]
      exact (p ⟨x,hx⟩).2
    obtain ⟨r, hr, _, sections⟩ := coord.uniform_sections avoids
    obtain ⟨s, cont, _, proj, base⟩ := sections x hx (mem_ball_self hr)
    have nz : deriv f x ≠ 0 := by
      refine deriv_ne_zero_of_section (analytic x hx) base ?_ ?_
      · filter_upwards [ball_mem_nhds (f x) hr] with y hy
        exact cont.continuousAt (isOpen_ball.mem_nhds hy)
      · filter_upwards [ball_mem_nhds (f x) hr] with y hy
        exact proj y hy
    let h := (analytic x hx).hasStrictDerivAt.hasStrictFDerivAt_equiv nz
    exact ⟨h.toOpenPartialHomeomorph f, h.mem_toOpenPartialHomeomorph_source, rfl⟩
  have coeLoc : IsLocalHomeomorphOn (Subtype.val : D → ℂ) univ :=
    op.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
  have comp : IsLocalHomeomorph (Subtype.val ∘ p : D → ℂ) := by
    rw [show (Subtype.val ∘ p : D → ℂ) = f ∘ Subtype.val from funext read]
    exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (loc.comp coeLoc fun z _ => z.2)
  have ploc : IsLocalHomeomorph p :=
    IsLocalHomeomorph.of_comp (g := (Subtype.val : PuncturedPlane → ℂ))
      comp punctured_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      (Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr comp.continuous)
  intro y
  obtain ⟨r, hr, patch, sections⟩ := coord.uniform_sections y.2
  let V := (Subtype.val : PuncturedPlane → ℂ) ⁻¹' ball (y:ℂ) r
  have openV : IsOpen V := isOpen_ball.preimage continuous_subtype_val
  have connected : IsPreconnected V := by
    apply Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image.mp
    have eq : Subtype.val '' V = ball (y:ℂ) r := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩; exact hz
      · intro z hz; exact ⟨⟨z, patch.avoids z hz⟩, hz, rfl⟩
    rw [eq]
    exact patch.convex.isPreconnected
  refine evenlyCovered_of_sections ploc (show y ∈ V from mem_ball_self hr) openV connected ?_
  intro e he
  have fe : f e ∈ ball (y:ℂ) r := by rw [← read e]; exact he
  obtain ⟨s, cont, maps, proj, base⟩ := sections e e.2 fe
  let t (w : PuncturedPlane) : D := if hw : w ∈ V then ⟨s w, maps hw⟩ else e
  have teq (w : PuncturedPlane) (hw : w ∈ V) : (t w : ℂ) = s w := by simp [t, hw]
  refine ⟨t, ?_, ?_, ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    apply Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
    have c : ContinuousOn (s ∘ Subtype.val) V :=
      cont.comp continuous_subtype_val.continuousOn (fun _ hw => hw)
    exact (continuousOn_iff_continuous_domRestrict.mp c).congr fun w => (teq _ w.2).symm
  · intro w hw
    apply Subtype.ext
    rw [read, teq w hw, proj _ hw]
  · apply Subtype.ext
    rw [teq _ he, read, base]

end KiwiLean.R400.BECoveringCriterion

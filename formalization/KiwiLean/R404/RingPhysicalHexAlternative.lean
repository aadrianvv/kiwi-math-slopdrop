import KiwiLean.R404.Dec23ClosedSquareHex
import KiwiLean.R404.RingColorContinuumWalk
import KiwiLean.R404.RingWiredExterior
/-! # A physical Hex alternative on every continuous filling
This theorem uses color-restricted connected sets of actual hexagons,
not an ambient topological dual crossing with arbitrary boundary colors. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set MeasureTheory KiwiLean.R404.Triangular KiwiLean.R404.SquareDuality
open scoped unitInterval
def faceContact (F : board→ℂ) (V S : Set Site) (axis : Bool) (v:squareI) : Prop :=
  ∀ u∈edge axis v, ∀ x∈V, F u ∈ tile x → x∈S

theorem lift_color_touch {V W S T : Set Site} {F : board→ℂ} (fc : Continuous F)
    (wv : W⊆V) {axis : Bool} (one : faceContact F V S axis 0) (two : faceContact F V T axis 1)
    (hit : touches (F ⁻¹' unionTiles W) (edge axis 0) (edge axis 1)) :
    KiwiLean.R404.Triangular.RimRead.across W S T := by
  obtain ⟨K,_kc,kr,kw,⟨u,uk,us⟩,⟨v,vk,vt⟩⟩ := hit
  obtain ⟨p,pw,pu⟩ := mem_union.mp (kw uk)
  obtain ⟨q,qw,qv⟩ := mem_union.mp (kw vk)
  have covers : F '' K ⊆ unionTiles W := image_subset_iff.mpr kw
  exact ⟨p,one u us p (wv pw) pu,q,two v vt q (wv qw) qv,
    color_walk_of_continuum (kr.image F fc.continuousOn) covers pw qw
      (mem_image_of_mem F uk) (mem_image_of_mem F vk) pu qv⟩

theorem four_site_hex {V S T U P : Set Site} {F : board→ℂ} (fc : Continuous F)
    (boardV : ∀u, F u∈unionTiles V)
    (s : faceContact F V S false 0) (t : faceContact F V T false 1)
    (u : faceContact F V U true 0) (p : faceContact F V P true 1) (W : Set Site) :
    KiwiLean.R404.Triangular.RimRead.across (W∩V) S T ∨ KiwiLean.R404.Triangular.RimRead.across (Wᶜ∩V) U P := by
  have cover (x : board) : x∈F ⁻¹' unionTiles (W∩V) ∨ x∈F ⁻¹' unionTiles (Wᶜ∩V) := by
    obtain ⟨i,iv,ie⟩ := mem_union.mp (boardV x)
    by_cases iw : i∈W
    · exact .inl (mem_union.mpr ⟨i,⟨iw,iv⟩,ie⟩)
    exact .inr (mem_union.mpr ⟨i,⟨iw,iv⟩,ie⟩)
  rcases closed_square_hex ((closed_all _).preimage fc) ((closed_all _).preimage fc) cover with h|h
  · exact .inl (lift_color_touch fc inter_subset_right s t h)
  exact .inr (lift_color_touch fc inter_subset_right u p h)
#print axioms four_site_hex
end KiwiLean.R398.Arm.Transform.Stop.Peel

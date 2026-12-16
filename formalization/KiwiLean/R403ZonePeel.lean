import KiwiLean.R403ShortFace
import Mathlib.Analysis.LocallyConvex.Separation

/-! # Removing a segment by projection and separation

Every supporting direction on the transverse projection carries a
translate of the segment. Hence the projection of the erosion is the
whole projection. The remaining assertion on each fibre is an interval
calculation.
-/

set_option autoImplicit false

open Set
open scoped Classical Pointwise
noncomputable section
namespace KiwiLean.R403.Zones

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {x y v : E}

private theorem fibre (hk : Convex ℝ K) (hy : y ∈ edgeErosion K v) {t : ℝ}
    (hx : y+t • v ∈ K) : y+t • v ∈ edgeErosion K v + segment ℝ (0:E) v := by
  let L := {s : ℝ | y+s • v ∈ K}
  have hi : Convex ℝ L := by
    simpa only [L,preimage,AffineMap.lineMap_apply_module',add_sub_cancel_left,add_comm _ y]
      using hk.affine_preimage (AffineMap.lineMap y (y+v))
  by_cases hm : t ∈ Icc (0:ℝ) 1
  · exact ⟨y,hy,t • v,by rw [segment_eq_image]; exact ⟨t,hm,by simp⟩,rfl⟩
  rcases not_and_or.mp hm with ht | ht
  · have h1 : (1:ℝ) ∈ L := by simpa [L] using hy.2
    have hu : y+(t+1) • v ∈ K := hi.ordConnected.out hx h1
      (show t+1 ∈ Icc t 1 by constructor <;> linarith)
    rw [add_smul,one_smul,← add_assoc] at hu
    exact ⟨_,⟨hx,hu⟩,_,left_mem_segment ℝ (0:E) v,add_zero _⟩
  · have h0 : (0:ℝ) ∈ L := by simpa [L] using hy.1
    have hu : y+(t-1) • v ∈ K := hi.ordConnected.out h0 hx
      (show t-1 ∈ Icc 0 t by constructor <;> linarith)
    have he : y+(t-1) • v + v = y+t • v := by module
    exact ⟨_,⟨hu,he.symm ▸ hx⟩,_,right_mem_segment ℝ (0:E) v,he⟩

namespace ShortFace

variable (B : ShortFace K)

/-- Project along the selected direction onto a complementary subspace. -/
private def proj : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (B.l B.v)⁻¹ • (B.l.smulRight B.v)

private theorem proj_v : B.proj B.v = 0 := by
  change B.v - (B.l B.v)⁻¹ • (B.l B.v • B.v) = 0
  rw [← mul_smul,inv_mul_cancel₀ B.lv.ne,one_smul,sub_self]

theorem decomposition (hc : IsCompact K) (hk : Convex ℝ K) (hf : (fan K).Finite)
    (hs : ∀ l, CentrallySymmetric (face K l)) :
    K = edgeErosion K B.v + segment ℝ (0:E) B.v := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    have hproj : B.proj x ∈ B.proj '' edgeErosion K B.v := by
      by_contra h
      have hconv : Convex ℝ (B.proj '' edgeErosion K B.v) :=
        (convex_edgeErosion hk B.v).linear_image B.proj.toLinearMap
      obtain ⟨g,b,h₁,h₂⟩ := geometric_hahn_banach_closed_point hconv
        ((compact_edgeErosion hc B.v).image B.proj.continuous).isClosed h
      obtain ⟨y,hy,hy'⟩ := B.all_normals hc ⟨x,hx⟩ hf hs (g.comp B.proj)
        (by rw [ContinuousLinearMap.comp_apply,B.proj_v,map_zero])
      exact (lt_irrefl _) ((h₁ _ (mem_image_of_mem B.proj ⟨hy.1,hy'.1⟩)).trans
        (h₂.trans_le (hy.2 x hx)))
    obtain ⟨y,hy,he⟩ := hproj
    have he' : B.proj (x-y) = 0 := by rw [map_sub,he,sub_self]
    change x-y - (B.l B.v)⁻¹ • (B.l (x-y) • B.v) = 0 at he'
    rw [← mul_smul, sub_eq_zero] at he'
    have hxy : x = y + ((B.l B.v)⁻¹ * B.l (x-y)) • B.v := by rw [← he']; abel
    rw [hxy] at hx ⊢
    exact fibre hk hy hx
  · rintro _ ⟨y,hy,w,hw,rfl⟩
    rw [segment_eq_image] at hw
    obtain ⟨t,ht,rfl⟩ := hw
    simpa only [smul_zero,zero_add,add_sub_cancel_left] using hk.add_smul_sub_mem hy.1 hy.2 ht

end ShortFace
end KiwiLean.R403.Zones

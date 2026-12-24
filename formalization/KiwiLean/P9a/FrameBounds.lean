import KiwiLean.P9a.BodyFrame
import KiwiLean.P9a.AxisPacking

/-! Scale-dependent lattice budgets in one normalized frame. -/
namespace KiwiLean.P9a.Geometry
open Set Wave2_6 Metric MeasureTheory
open scoped RealInnerProductSpace Classical
noncomputable section

def payload (d : ℕ) (L R s κ V : ℝ) :=
  2 * Real.exp 2 * L * (aspect d R s * (s^d * κ)) / V

variable {d : ℕ} {P : Poly d}

theorem cap_pos (hd : 0 < d) : 0 < capRadius d := by
  unfold capRadius
  positivity

theorem cap_fit (hd : 0 < d) : capRadius d ≤ 1/(2*(d:ℝ))*coreRadius d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  unfold capRadius coreRadius
  field_simp
  norm_num

namespace Frame
variable (F : Frame P)

theorem thin_levels (hd : 0 < d)
    (h : ShortDual (transported F.g) ((d:ℝ)^3/capRadius d)) :
    ∃ f : ZVec d →ₗ[ℤ] ℤ, f ≠ 0 ∧ ((P.pts.image f).card : ℝ) ≤ 16*(d:ℝ)^6 + 1 := by
  obtain ⟨y, hy, hb, hi⟩ := h
  obtain ⟨f, hf, he⟩ := integral_form F.g hy hi
  refine ⟨f, hf, ?_⟩
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [show 16*(d:ℝ)^6 = 2*((d:ℝ)^3/capRadius d * d) by unfold capRadius; field_simp; ring]
  apply integer_layers P.pts f (f F.o) (by have := cap_pos hd; positivity)
  intro z hz
  have hh : site F.g F.o z ∈ closedBall 0 d :=
    F.small (F.subset (subset_convexHull ℝ _ ⟨z, hz, rfl⟩))
  rw [mem_closedBall, dist_zero_right] at hh
  rw [← Int.cast_sub, ← map_sub, ← he]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hb hh (norm_nonneg _)
    (by have := cap_pos hd; positivity))

variable (μ : Measure (Space d)) [μ.IsAddHaarMeasure]

theorem volume_pos (hd : 0 < d) : 0 < μ.real F.K :=
  ENNReal.toReal_pos ((measure_closedBall_pos μ F.q
    (show 0 < coreRadius d by unfold coreRadius; positivity)).trans_le
      (measure_mono F.inner)).ne' F.compact.measure_ne_top

theorem volume_bound : μ.real F.K ≤ (d:ℝ)^d * μ.real (closedBall 0 1) := by
  refine (measureReal_mono F.small (isCompact_closedBall _ _).measure_ne_top).trans_eq ?_
  rw [Measure.addHaar_real_closedBall' μ 0 (Nat.cast_nonneg d), finrank_euclideanSpace_fin]

def budget (s : ℝ) : ℝ :=
  payload d P.pts.card (capRadius d) s (μ.real (closedBall 0 1)) (μ.real F.K)

theorem packed {s : ℝ} {n p : Space d}
    (hd : 0 < d) (hs : 0 < s) (hs' : s ≤ capRadius d) (hn : ‖n‖ = 1)
    (h : Ready (transported F.g) n d (capRadius d) ((d:ℝ)^3) s)
    (Q : Poly d)
    (hq : ∀ z ∈ Q.pts, site F.g F.o z ∈
      oval n (aspect d (capRadius d) s) p ((1+1/(d:ℝ))*s)) :
    (Q.pts.card : ℝ) ≤ F.budget μ s := by
  let V := Q.pts.image (site F.g F.o)
  let W := P.pts.image (site F.g F.o)
  have hh := oval_packing μ hd (cap_pos hd) hs hs' (cap_fit hd) F.g (p := p)
    F.compact F.convex F.inner hn h V W
    (by
      intro v hv
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv
      exact (mem_transported _ _).mpr ⟨z-F.o, rfl⟩)
    (by
      intro v hv
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
      exact hq z hz)
    (by
      intro v hv hl
      obtain ⟨z, hz, rfl⟩ := F.trace v hv hl
      exact Finset.mem_image_of_mem _ hz)
  rw [show V.card = Q.pts.card from Finset.card_image_of_injective _ (site_injective _ _),
    show W.card = P.pts.card from Finset.card_image_of_injective _ (site_injective _ _)] at hh
  exact (le_div_iff₀ (F.volume_pos μ hd)).mpr hh

end Frame
#print axioms Frame.packed
#print axioms Frame.thin_levels
end
end KiwiLean.P9a.Geometry

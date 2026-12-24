import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import KiwiLean.P9a.AxisTransition
import KiwiLean.P9a.TranslationPacking
import KiwiLean.P9a.BodyScale

/-! Transfer from local ovals to the original trace using finite translation
counting. -/
namespace KiwiLean.P9a.Geometry
open Set MeasureTheory Metric
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n p x c : E} {D a s : ℝ}

theorem oval_pad (hx : x ∈ oval n a p ((1+1/D)*s))
    (hc : c ∈ oval n a 0 (s/D)) :
    x-c ∈ oval n a p ((1+2/D)*s) := by
  obtain ⟨v, hv, rfl⟩ := mem_oval.mp hx
  obtain ⟨w, hw, rfl⟩ := mem_oval.mp hc
  refine mem_oval.mpr ⟨v-w, (norm_sub_le _ _).trans ((add_le_add hv hw).trans_eq ?_), ?_⟩
  · ring
  rw [map_sub, zero_add]
  abel

theorem oval_radius (hn : ‖n‖ = 1) (hD : 1 ≤ D) (ha : 0 < a) (ha' : a ≤ D)
    (hc : c ∈ oval n a 0 (s/D)) : ‖c‖ ≤ s := by
  obtain ⟨w, hw, rfl⟩ := mem_oval.mp hc
  rw [zero_add]
  refine (stretch_bound hn hD ((abs_of_pos ha).trans_le ha') w).trans ?_
  exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))

variable {d : ℕ}

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 600000 in
theorem oval_packing (μ : Measure (Space d)) [μ.IsAddHaarMeasure]
    (hd : 0 < d) {R r : ℝ} (hR : 0 < R) (hs : 0 < s) (hs' : s ≤ R)
    (hr : R ≤ 1/(2*(d:ℝ))*r) (g : RVec d ≃ₗ[ℝ] Space d)
    {K : Set (Space d)} {q n p : Space d}
    (hk : IsCompact K) (hK : Convex ℝ K) (hi : closedBall q r ⊆ K)
    (hn : ‖n‖ = 1) (h : Ready (transported g) n d R ((d:ℝ)^3) s)
    (V W : Finset (Space d)) (hV : ∀ v ∈ V, v ∈ transported g)
    (h₁ : ∀ v ∈ V, v ∈ oval n (aspect d R s) p ((1+1/(d:ℝ))*s))
    (h₂ : ∀ v ∈ K, v ∈ transported g → v ∈ W) :
    (V.card : ℝ) * μ.real K ≤
      2 * Real.exp 2 * (W.card : ℝ) * (aspect d R s * (s^d * μ.real (closedBall 0 1))) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ht : 1/(2*(d:ℝ)) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨ha, ha'⟩ := aspect_bound hd' hR hs hs'
  have hh := translation_packing μ (transported g)
    (rescale_compact hk q (1-1/(2*(d:ℝ))))
    (oval_compact n (aspect d R s) p ((1+2/(d:ℝ))*s))
    (standard_cover g hn hd ha hs h.1) V W hV
    (fun v hv _ hc ↦ oval_pad (h₁ v hv) hc)
    (by
      rintro _ ⟨v, hv, rfl⟩ c hc hL
      exact h₂ _ (shrink_add hK hi (by positivity) ht hv
        ((oval_radius hn hd' ha ha' hc).trans (hs'.trans hr))) hL)
  rw [rescale_volume μ q (sub_nonneg.mpr ht), oval_volume μ hn ha.le (by positivity),
    finrank_euclideanSpace_fin, mul_pow] at hh
  have hL := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (erosion_bound hd) (measureReal_nonneg (μ := μ) (s := K)))
    (Nat.cast_nonneg (α := ℝ) V.card)
  have he := dilation_bound hd (by norm_num : (0:ℝ) ≤ 2)
  have hh' := mul_le_mul_of_nonneg_right he
    (show 0 ≤ (W.card : ℝ) * aspect d R s * s^d * μ.real (closedBall 0 1) from
      mul_nonneg (by positivity) measureReal_nonneg)
  linarith only [hL.trans hh, hh']

#print axioms oval_packing
end
end KiwiLean.P9a.Geometry

import KiwiLean.R403SweepSections

/-!
# R403 §6: covering gains and charging disjoint losses

Project an exterior point onto a high supporting plane along the axis
from one supporting point to the other. The projection is within O(t)
of the body. For the loss use the opposite section, trimmed along the
other low planes and contracted by 1−t/width. Convexity puts every
point of this prism in K, but the swept body has left it behind.
-/

set_option autoImplicit false
open MeasureTheory Set Module Filter Topology Metric
open scoped ENNReal Pointwise

noncomputable section
namespace KiwiLean.R403.SweepDirection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (D : SweepDirection K) {ι : Type*} {R t : ℝ}

private theorem sweep_point (hR : ∀ x ∈ K, ‖x‖ ≤ R) {x : E}
    (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ reflectionSweep K t) :
    ‖x‖ ≤ R ∧ ∃ y ∈ K, ‖x-y‖ ≤ 2*R*t := by
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_reflectionSweep hx
  have ht' := sub_nonneg.mpr ht.2
  constructor
  · apply (norm_sub_le _ _).trans
    rw [norm_smul_of_nonneg ht',norm_smul_of_nonneg ht.1]
    linarith [mul_le_mul_of_nonneg_left (hR _ hy) ht',mul_le_mul_of_nonneg_left (hR _ hz) ht.1]
  · refine ⟨y,hy,?_⟩
    rw [show (1-t) • y - t • z - y = -(t • (y+z)) by module,
      norm_neg,norm_smul_of_nonneg ht.1]
    linarith [mul_le_mul_of_nonneg_left
      ((norm_add_le y z).trans (add_le_add (hR _ hy) (hR _ hz))) ht.1]

def shrink (t : ℝ) : ℝ := 1 - t / (D.f D.q - D.f D.p)

theorem shrink_bounds (ht : 0 < t) (ht' : t ≤ (D.f D.q - D.f D.p) / 2) :
    D.shrink t ∈ Icc (1/2:ℝ) 1 := by
  have hd := sub_pos.mpr D.width
  have h : t / (D.f D.q - D.f D.p) ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith)
  unfold shrink
  constructor <;> linarith [div_pos ht hd]

theorem shrink_limit : Tendsto D.shrink (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous D.shrink := continuous_const.sub (continuous_id.div_const _)
  have he : D.shrink 0 = 1 := by simp [shrink]
  exact he ▸ h.continuousWithinAt (x := 0) (s := Ioi 0)

variable [FiniteDimensional ℝ E]

def gainedPrism (R t : ℝ) := D.prism D.q (D.outerBase R t) (Icc 0 t)

def lostPrism (H : ι → SweepDirection K) (i : ι) (t : ℝ) :=
  D.prism D.p (D.shrink t • D.innerBase H i t) (Ioo 0 t)

theorem gained_cover (hR : ∀ x ∈ K, ‖x‖ ≤ R) {x : E}
    (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ reflectionSweep K t)
    (hbad : D.f D.q < D.f x) : x ∈ D.gainedPrism R t := by
  let s := D.f x - D.f D.q
  have hs : s ∈ Ioc 0 t :=
    ⟨sub_pos.mpr hbad,sub_le_iff_le_add'.mpr (D.bounds ht hx).2⟩
  have hv : x - D.q - s • D.axis ∈ D.f.ker := by
    change D.f (x - D.q - s • D.axis) = 0
    rw [map_sub,map_sub,map_smul,D.axis_value,smul_eq_mul,mul_one]
    exact sub_self _
  let v : D.f.ker := ⟨_,hv⟩
  have he : x = D.q + (v:E) + s • D.axis := by
    change x = D.q + (x-D.q-s • D.axis) + s • D.axis
    abel
  refine D.mem_prism.mpr ⟨v,?_,s,⟨hs.1.le,hs.2⟩,he⟩
  obtain ⟨hx',y,hy,hxy⟩ := sweep_point hR ht hx
  have hb : ‖s • D.axis‖ ≤ t * ‖D.axis‖ := by
    rw [norm_smul_of_nonneg hs.1.le]
    exact mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
  constructor
  · rw [mem_closedBall,dist_zero_right]
    change ‖x - D.q - s • D.axis‖ ≤ R + ‖D.q‖ + ‖D.axis‖
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_sub_le _ _).trans (add_le_add_left hx' _)
    · exact hb.trans (mul_le_of_le_one_left (norm_nonneg _) ht.2)
  · refine (infDist_le_dist_of_mem hy).trans ?_
    rw [dist_eq_norm,show D.q + (v:E) - y = x - y - s • D.axis by
      conv_rhs => rw [he]
      abel]
    exact (norm_sub_le _ _).trans ((add_le_add hxy hb).trans_eq (by ring))

/-- The lower prism remains inside by interpolating between a base
point and the segment joining the two supports. -/
theorem lost_inside (hc : Convex ℝ K) (H : ι → SweepDirection K) (i : ι)
    (ht : 0 < t) (ht' : t ≤ (D.f D.q - D.f D.p)/2) {x : E}
    (hx : x ∈ D.lostPrism H i t) :
    x ∈ K ∧ D.f x < D.f D.p + t ∧
      ∀ j, j ≠ i → (H j).f (H j).p + t ≤ (H j).f x := by
  obtain ⟨u,hu,s,hs,hx⟩ := D.mem_prism.mp hx
  obtain ⟨v,hv,rfl⟩ := Set.mem_smul_set.mp hu
  have h0 := D.shrink_bounds ht ht'
  have hk : D.p + (v:E) ∈ K := hv.1
  let y := D.p + (s/t) • (D.q - D.p)
  have hy : y ∈ K := by
    have hh := hc.lineMap_mem D.low D.high
      (show s/t ∈ Icc (0:ℝ) 1 from ⟨(div_pos hs.1 ht).le,(div_le_one ht).mpr hs.2.le⟩)
    rw [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,add_comm] at hh
    exact hh
  have he : x = D.shrink t • (D.p + (v:E)) + (1-D.shrink t) • y := by
    have hs' : (1-D.shrink t) * (s/t) = s * (D.f D.q - D.f D.p)⁻¹ := by
      unfold shrink
      field_simp
      ring
    rw [hx]
    change D.p + D.shrink t • (v:E) + s • D.axis = _
    unfold y axis
    rw [smul_add (1-D.shrink t),← mul_smul (1-D.shrink t) (s/t),hs',mul_smul]
    module
  have ha : 0 ≤ D.shrink t := by linarith [h0.1]
  have hb := sub_nonneg.mpr h0.2
  refine ⟨he.symm ▸ hc hk hy ha hb (by ring),?_,?_⟩
  · have hv' : D.f ((D.shrink t • v : D.f.ker):E) = 0 := (D.shrink t • v : D.f.ker).property
    rw [hx,map_add,map_add,hv',map_smul,D.axis_value,smul_eq_mul,mul_one,add_zero]
    exact add_lt_add_right hs.2 _
  · intro j hj
    rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have h₁ := mul_le_mul_of_nonneg_left (hv.2 j hj) ha
    have h₂ := mul_le_mul_of_nonneg_left ((H j).min _ hy) hb
    linarith [mul_le_mul_of_nonneg_right h0.1 ht.le]

end KiwiLean.R403.SweepDirection

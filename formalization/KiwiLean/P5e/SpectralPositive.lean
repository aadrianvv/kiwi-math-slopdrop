import KiwiLean.P5e.SpectralTrace
import KiwiLean.P5e.ConeSteer

/-! A nonzero nonnegative limiting profile is strictly positive in
the exterior. The open exterior in the ball is star-convex from a
small negative interior direction; nested-ball comparison propagates
zeros, and one dyadic step deals with the outer sphere. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set Filter KiwiLean.P5e.Squash
open scoped ENNReal Topology Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {v : E}

theorem connected_inside (hk : Pointed K) (hv : v ∈ K) (hn : v ≠ 0) :
    IsPreconnected (ball (0:E) 1 ∩ Kᶜ) := by
  let a := (1+‖v‖)⁻¹
  have ha : 0 < a := by unfold a; positivity
  let u := a • v
  have hu : u ∈ K := hk.smul _ ha.le _ hv
  have hu' : u ≠ 0 := smul_ne_zero ha.ne' hn
  have hx : -u ∈ ball (0:E) 1 := by
    rw [mem_ball,dist_zero_right,norm_neg]
    unfold u a
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ (by positivity),mul_one]
    linarith
  have hy : -u ∉ K := fun hh ↦ hu' (hk.pointed u hu hh)
  have he : StarConvex ℝ (-u) (ball (0:E) 1 ∩ Kᶜ) := by
    intro x h b c hb hc hbc
    refine ⟨convex_ball (0:E) 1 hx h.1 hb hc hbc,?_⟩
    rw [smul_neg,add_comm,← sub_eq_add_neg,show c = 1-b by linarith only [hbc]]
    exact hk.exterior_segment hu hu' h.2 ⟨hb,by linarith only [hc,hbc]⟩
  exact (he.isPathConnected ⟨hx,hy⟩).isConnected.isPreconnected

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {H : E → ℝ} {r : ℝ}

theorem Trace.positive (h : Trace K H) (hk : Pointed K) (hv : v ∈ K) (hn : v ≠ 0)
    (hu : 0 < ∫ x in ball (0:E) 1, H x) :
    ∀ x ∈ ball (0:E) 1, x ∉ K → 0 < H x := by
  let A := ball (0:E) 1 ∩ Kᶜ
  let U := A ∩ {x | 0 < H x}
  let Z := A ∩ {x | H x = 0}
  have ha : IsOpen A := isOpen_ball.inter hk.closed.isOpen_compl
  have hb : A ⊆ Disk E := inter_subset_left.trans ball_subset_closedBall
  have ho : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hh := ha.mem_nhds hx.1
    have he := h.cont.continuousAt (mem_of_superset hh hb)
    exact inter_mem hh (he (lt_mem_nhds (show 0 < H x from hx.2)))
  have hz : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hh := ha.mem_nhds hx.1
    obtain ⟨t,ht,he⟩ := nhds_basis_closedBall.mem_iff.mp hh
    exact inter_mem hh (mem_of_superset (ball_mem_nhds _ (half_pos ht))
      (fun y hy ↦ h.spread x t ht (he.trans hb) (he.trans inter_subset_right) hx.2 y hy))
  have hs : A ⊆ U ∪ Z := by
    intro x hx
    rcases (h.nonneg x).eq_or_lt with he|he
    · exact Or.inr ⟨hx,he.symm⟩
    exact Or.inl ⟨hx,he⟩
  have hu' : (A ∩ U).Nonempty := by
    by_contra hn'
    apply hu.not_ge
    refine setIntegral_nonpos measurableSet_ball (fun x hx ↦ ?_)
    by_cases hm : x ∈ K
    · exact (h.zero x hm).le
    have hi : x ∈ A := ⟨hx,hm⟩
    exact le_of_not_gt fun hh ↦ hn' ⟨x,hi,hi,hh⟩
  intro x hx h'
  by_contra! hne
  have hi : x ∈ A := ⟨hx,h'⟩
  obtain ⟨y,_,hy,hy'⟩ := connected_inside hk hv hn U Z ho hz hs hu'
    ⟨x,hi,hi,le_antisymm hne (h.nonneg x)⟩
  exact (show 0 < H y from hy.2).ne (show H y = 0 from hy'.2).symm

theorem Trace.mode (h : Trace K H) (hk : Pointed K) (hv : v ∈ K) (hn : v ≠ 0)
    (hr : 0 < r) (hu : 0 < ∫ x in ball (0:E) 1, H x)
    (hd : ∀ x ∈ Disk E, H ((2:ℝ)⁻¹ • x) = r * H x) :
    BallMode K r H := by
  refine ⟨hr,h.cont,h.meas,h.zero,?_,hd,h.mean⟩
  intro x hx h'
  have hy : (2:ℝ)⁻¹ • x ∈ ball (0:E) 1 := by
    have hh := mem_closedBall.mp hx
    rw [dist_zero_right] at hh
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith
  have he : (2:ℝ)⁻¹ • x ∉ K := by
    intro hh
    have ht := hk.smul 2 (by norm_num) _ hh
    rw [smul_inv_smul₀ (by norm_num)] at ht
    exact h' ht
  have hh := h.positive hk hv hn hu _ hy he
  rw [hd x hx] at hh
  exact pos_of_mul_pos_right hh hr.le

#print axioms Trace.mode
end
end KiwiLean.P5e.Cone.Caps

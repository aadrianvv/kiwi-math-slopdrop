import KiwiLean.P5e.PriceSphereMean
import Mathlib.MeasureTheory.Group.Measure

/-! A local minimum principle on a ball from the spherical mean property.
We use antipodes and a quadratic test, not the PDE maximum principle. -/
namespace KiwiLean.P5e.Cone.Mesh
open MeasureTheory Set Metric
open scoped Pointwise Classical
noncomputable section

variable {d : ℕ}

abbrev Surface (d : ℕ) := sphere (0 : Space d) 1

def opp (u : Surface d) : Surface d :=
  ⟨-u.val,by simpa only [mem_sphere,dist_zero_right,norm_neg] using u.property⟩

theorem opp_cont : Continuous (opp (d := d)) :=
  continuous_subtype_val.neg.subtype_mk _

theorem opp_map : ((volume : Measure (Space d)).toSphere).map opp =
    (volume : Measure (Space d)).toSphere := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply opp_cont.measurable hs,Measure.toSphere_apply' _ (hs.preimage
    opp_cont.measurable),Measure.toSphere_apply' _ hs]
  have he : Ioo (0:ℝ) 1 • (Subtype.val '' (opp ⁻¹' s)) =
      Neg.neg ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s : Set (Space d))) := by
    ext z
    constructor
    · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨r,hr,(opp u).val,⟨opp u,hu,rfl⟩,smul_neg r u.val⟩
    · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,he⟩
      have hh : opp (opp u) = u := Subtype.ext (neg_neg u.val)
      refine ⟨r,hr,(opp u).val,⟨opp u,show opp (opp u) ∈ s by rwa [hh],rfl⟩,?_⟩
      change r • -u.val = z
      change r • u.val = -z at he
      rw [smul_neg,he,neg_neg]
  rw [he,Measure.measure_preimage_neg]

variable [Nonempty (Fin d)] {K : Set (Space d)} {f : Space d → ℝ}

theorem SphereMean.pair (h : SphereMean K f) (hf : Continuous f)
    {z : Space d} {r : ℝ} (hr : 0 < r) (hk : closedBall z r ⊆ Kᶜ)
    {a : ℝ} (ha : 0 < a) :
    ∃ y : Space d, ‖y‖ = r ∧ f (z+y)+f (z-y)-2*f z < a := by
  let G := fun u : Surface d ↦ f (z+r • u.val)-f z
  let σ := (volume : Measure (Space d)).toSphere
  have hc : Continuous G := by unfold G; fun_prop
  have h₁ : (∫ u, G u ∂σ) = 0 := h z r hr hk
  have h₂ : (∫ u, G (opp u) ∂σ) = 0 := by
    rw [← integral_map opp_cont.measurable.aemeasurable hc.measurable.aestronglyMeasurable]
    exact (congrArg (fun μ ↦ ∫ u, G u ∂μ) opp_map).trans h₁
  by_contra! hh
  have hm (u : Surface d) : a ≤ G u + G (opp u) := by
    have hu : ‖r • u.val‖ = r := by
      rw [norm_smul,Real.norm_of_nonneg hr.le,mem_sphere_zero_iff_norm.mp u.property,mul_one]
    change a ≤ (f (z+r • u.val)-f z) + (f (z+r • -u.val)-f z)
    rw [smul_neg,← sub_eq_add_neg]
    linarith only [hh _ hu]
  have hi : Integrable G σ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun u ↦ G (opp u)) σ :=
    (hc.comp opp_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu := integral_mono (integrable_const a) (hi.add hj) hm
  rw [integral_const,smul_eq_mul,integral_add' hi hj,h₁,h₂,add_zero] at hu
  have hp : 0 < σ.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _)
  exact (mul_pos hp ha).not_ge hu

theorem SphereMean.ball (h : SphereMean K f) (hf : Continuous f) (hk : IsClosed K)
    (L : Space d →L[ℝ] ℝ) (hb : ∀ x ∈ sphere (0 : Space d) 1, 0 ≤ f x + L x)
    (hc : ∀ x ∈ K, 0 ≤ f x + L x) :
    ∀ x ∈ closedBall (0 : Space d) 1, 0 ≤ f x + L x := by
  intro x hx
  by_contra! hw
  let ε := -(f x + L x)/2
  have he : 0 < ε := by unfold ε; linarith
  let g := fun y : Space d ↦ f y + L y + ε*(1-‖y‖^2)
  have hg : Continuous g := by unfold g; fun_prop
  have hn : g x < 0 := by
    unfold g
    linarith only [show f x + L x = -2*ε by unfold ε; ring,he,mul_nonneg he.le (sq_nonneg ‖x‖)]
  obtain ⟨z,hz,hmin⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨x,hx⟩ hg.continuousOn
  have hz' : g z < 0 := lt_of_le_of_lt (hmin hx) hn
  have hu : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
  have ht : ‖z‖ < 1 := by
    refine hu.lt_of_ne (fun hh ↦ ?_)
    unfold g at hz'
    rw [hh,one_pow,sub_self,mul_zero,add_zero] at hz'
    exact hz'.not_ge (hb _ (mem_sphere_zero_iff_norm.mpr hh))
  have hs : z ∉ K := by
    intro hzK
    exact hz'.not_ge (add_nonneg (hc _ hzK)
      (mul_nonneg he.le (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hu))))
  obtain ⟨r,hr,hh⟩ := nhds_basis_closedBall.mem_iff.mp
    ((isOpen_ball.inter hk.isOpen_compl).mem_nhds
      (show z ∈ Metric.ball (0 : Space d) 1 ∩ Kᶜ from ⟨by simpa [mem_ball] using ht,hs⟩))
  obtain ⟨y,hy,hf'⟩ := h.pair hf hr (hh.trans inter_subset_right)
    (by positivity : 0 < 2*ε*r^2)
  have hb' : closedBall z r ⊆ closedBall (0 : Space d) 1 := hh.trans
    (inter_subset_left.trans ball_subset_closedBall)
  have h₁ : g z ≤ g (z+y) := hmin (hb' (by simp [mem_closedBall,dist_eq_norm,hy]))
  have h₂ : g z ≤ g (z-y) := hmin (hb' (by simp [mem_closedBall,hy]))
  unfold g at h₁ h₂
  rw [map_add] at h₁
  rw [map_sub] at h₂
  have hp := parallelogram_law_with_norm ℝ z y
  rw [hy] at hp
  linarith only [hf',h₁,h₂,congrArg (fun t : ℝ ↦ ε*t) hp]

#print axioms SphereMean.ball
end
end KiwiLean.P5e.Cone.Mesh

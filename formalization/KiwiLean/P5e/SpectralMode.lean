import KiwiLean.P5e.PriceDegree

/-! A homogeneous mean mode is an ambient formulation of angular
Dirichlet data. Restricting to a nodal region turns even a signed
competitor into a positive price. No boundary derivative is needed. -/
namespace KiwiLean.P5e.Cone.Mesh
open MeasureTheory Set Metric Filter KiwiLean.P5e.Squash Real RestartD
open scoped Topology
noncomputable section

variable {d : ℕ} {K : Set (Space d)} {f g : Space d → ℝ} {p q : ℝ} {v : Space d}

/-- Signed homogeneous, zero on the closed cone, with the classical
local mean-value property on its complement. -/
structure Mode (K : Set (Space d)) (q : ℝ) (g : Space d → ℝ) : Prop where
  cont : Continuous g
  zero : ∀ z ∈ K, g z = 0
  homogeneous : ∀ r : ℝ, 0 < r → ∀ z, g (r • z) = r^q*g z
  mean : SphereMean K g
  nonzero : ∃ z, g z ≠ 0

def nodal (g : Space d → ℝ) := {z | g z ≤ 0}

theorem Mode.rescale (h : Mode K q g) (a : ℝ) (ha : a ≠ 0) :
    Mode K q (fun z ↦ a*g z) := by
  obtain ⟨z,hz⟩ := h.nonzero
  refine ⟨continuous_const.mul h.cont,fun z hz ↦ by rw [h.zero z hz,mul_zero],
    fun r hr z ↦ ?_,?_,z,mul_ne_zero ha hz⟩
  · rw [h.homogeneous r hr]; ring
  · intro x r hr hh
    simp_rw [← mul_sub]
    rw [integral_const_mul,h.mean x r hr hh,mul_zero]

theorem Mode.nodal_closed (h : Mode K q g) : IsClosed (nodal g) :=
  isClosed_le h.cont continuous_const

theorem Mode.nodal_smul (h : Mode K q g) (hk : (0 : Space d) ∈ K)
    (a : ℝ) (ha : 0 ≤ a) (x : Space d) (hx : x ∈ nodal g) :
    a • x ∈ nodal g := by
  change g (a • x) ≤ 0
  rcases ha.eq_or_lt with he|he
  · rw [← he,zero_smul,h.zero _ hk]
  rw [h.homogeneous _ he]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hx

theorem Mode.subset_nodal (h : Mode K q g) : K ⊆ nodal g :=
  fun x hx ↦ (h.zero x hx).le

theorem Mode.nodal_price (h : Mode K q g) (hv : g (-v) = 1) :
    HarmonicPrice (nodal g) v q (fun z ↦ max (g z) 0) := by
  refine ⟨h.cont.max continuous_const,fun _ ↦ le_max_right _ _,
    fun z ↦ by simp [nodal],by simp [hv],?_,?_⟩
  · intro r hr z
    rw [h.homogeneous _ hr,mul_max_of_nonneg _ _ (by positivity : 0 ≤ r^q),mul_zero]
  · intro z r hr hh
    have hu (x : Space d) (hx : x ∈ closedBall z r) : 0 < g x := lt_of_not_ge (hh hx)
    have he (u : sphere (0 : Space d) 1) : z + r • u.val ∈ closedBall z r := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
        Real.norm_of_nonneg hr.le,mem_sphere_zero_iff_norm.mp u.property,mul_one]
    simp_rw [fun u ↦ max_eq_left (hu _ (he u)).le,
      max_eq_left (hu z (mem_closedBall_self hr.le)).le]
    exact h.mean z r hr (hh.trans (compl_subset_compl.mpr h.subset_nodal))

theorem HarmonicPrice.mode (h : HarmonicPrice K v p f) : Mode K p f := by
  refine ⟨h.cont,fun z hz ↦ ?_,h.homogeneous,h.mean,-v,by rw [h.normalized]; norm_num⟩
  exact le_antisymm (le_of_not_gt fun hu ↦ (h.positive _).mpr hu hz) (h.nonneg _)

theorem Mode.pos_degree (h : Mode K q g) (hk : (0:Space d) ∈ K) : 0 < q := by
  by_contra! hq
  obtain ⟨x,hx⟩ := h.nonzero
  have ht : Tendsto (fun r : ℝ ↦ ‖g (r • x)‖) (𝓝[>] 0) (𝓝 0) := by
    have hf : Continuous (fun r : ℝ ↦ ‖g (r • x)‖) :=
      (h.cont.comp (continuous_id.smul continuous_const)).norm
    simpa only [zero_smul,h.zero _ hk,norm_zero] using (hf.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 ∧ ‖g (r • x)‖ < ‖g x‖ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
      ht.eventually (gt_mem_nhds (norm_pos_iff.mpr hx))] with r hr h₁ h₂
    exact ⟨hr,h₁,h₂⟩
  obtain ⟨r,hr,h₁,h₂⟩ := he.exists
  have hu := rpow_le_rpow_of_exponent_ge hr h₁.le hq
  rw [rpow_zero] at hu
  rw [h.homogeneous r hr,norm_mul,Real.norm_of_nonneg (by positivity)] at h₂
  exact h₂.not_ge (le_mul_of_one_le_left (norm_nonneg _) hu)

#print axioms Mode.nodal_price
#print axioms Mode.pos_degree
end
end KiwiLean.P5e.Cone.Mesh

import KiwiLean.P5e.PolarSphere
import KiwiLean.P5e.SpectralMaximum

/-! No nonpositive spectral parameter is silently removed from the
classical spectrum. A single positive Dirichlet mode of positive
parameter excludes all such signed competitors by an interior maximum. -/
namespace KiwiLean.P5e.Cone.Mesh
open Metric Set Filter InnerProductSpace Laplacian
open scoped Topology
noncomputable section

variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {φ ψ : Directions d → ℝ} {a b : ℝ}

theorem DirichletMode.laplace (h : DirichletMode K a φ)
    (u : Directions d) (hu : u.val ∉ K) :
    Δ (angularExtension φ) u.val = -a * φ u := by
  have he := h.eigen u hu
  rw [spherical_eq_ambient (h.regular u hu)] at he
  linarith only [he]

private theorem sphere_local_max {F : EuclideanSpace ℝ (Fin d) → ℝ} {w : Directions d → ℝ}
    (hw : ∀ x : EuclideanSpace ℝ (Fin d), ∀ hx : x ≠ 0, F x = w (direction x hx))
    (hu : ∀ u : Directions d, F u.val = w u)
    {u : Directions d} (hm : ∀ v, w v ≤ w u) : IsLocalMax F u.val := by
  change ∀ᶠ x in 𝓝 u.val, F x ≤ F u.val
  filter_upwards [eventually_ne_nhds (direction_ne u)] with x hx
  rw [hu u,hw x hx]
  exact hm _

theorem DirichletMode.pos_of_positive_mode (h : DirichletMode K a φ)
    (hp : DirichletMode K b ψ) (hb : 0 < b)
    (hψ : ∀ u : Directions d, u.val ∉ K → 0 < ψ u) : 0 < a := by
  by_contra! ha
  obtain ⟨v,hv⟩ := h.nonzero
  have hv' : 0 < ψ v := hψ _ (fun h' ↦ hv (h.zero _ h'))
  let s := φ v
  let c := s^2 / (2 * ψ v)
  have hs : 0 < s^2 := sq_pos_of_ne_zero hv
  have hc : 0 < c := div_pos hs (by positivity)
  let w (u : Directions d) := s*φ u - c*ψ u
  have hw : Continuous w := (continuous_const.mul h.cont).sub (continuous_const.mul hp.cont)
  have he : c*ψ v = s^2/2 := by unfold c; field_simp
  have hvw : 0 < w v := by
    change 0 < s*s - c*ψ v
    linarith only [he,hs]
  let _ : CompactSpace (Directions d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨u,_,hm⟩ := isCompact_univ.exists_isMaxOn ⟨v,mem_univ _⟩ hw.continuousOn
  have hu : 0 < w u := hvw.trans_le (hm (mem_univ v))
  have hk : u.val ∉ K := by
    intro hk
    simp [w,h.zero u hk,hp.zero u hk] at hu
  let F := s • angularExtension φ - c • angularExtension ψ
  have hmax : IsLocalMax F u.val := by
    refine sphere_local_max (w := w) ?_ ?_ (fun z ↦ hm (mem_univ z))
    · intro x hx
      simp only [F,w,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,angular_off _ hx]
    · intro z
      simp only [F,w,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,angular_unit]
  have h₁ : ContDiffAt ℝ 2 (s • angularExtension φ) u.val := (h.regular u hk).const_smul s
  have h₂ : ContDiffAt ℝ 2 (c • angularExtension ψ) u.val := (hp.regular u hk).const_smul c
  have hh := laplacian_nonpos_of_isLocalMax (u := F) (h₁.sub h₂) hmax
  unfold F at hh
  rw [h₁.laplacian_sub h₂,laplacian_smul _ (h.regular u hk),
    laplacian_smul _ (hp.regular u hk),smul_eq_mul,smul_eq_mul,
    h.laplace u hk,hp.laplace u hk] at hh
  have hu' := hψ u hk
  have ht : 0 < s*φ u := (mul_pos hc hu').trans (sub_pos.mp hu)
  have hn := mul_nonneg (neg_nonneg.mpr ha) ht.le
  linarith only [hh,hn,mul_pos hc (mul_pos hb hu')]

#print axioms DirichletMode.pos_of_positive_mode
end
end KiwiLean.P5e.Cone.Mesh

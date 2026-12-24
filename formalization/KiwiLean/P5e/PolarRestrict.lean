import KiwiLean.P5e.PolarExtend
import KiwiLean.P5e.SpectralMode

/-! The converse angular calculation: restricting a signed homogeneous
harmonic function gives a classical Dirichlet eigenfunction, with no
boundary differentiability assumption. -/
namespace KiwiLean.P5e.Cone.Mesh
open Metric Set Filter InnerProductSpace Laplacian KiwiLean.P5e.Squash Real
open scoped Topology
noncomputable section

variable {d : ℕ} {K : Set (Space d)} {f : Space d → ℝ} {q : ℝ}

def angularPart (f : Space d → ℝ) (u : Directions d) := f u.val

theorem Mode.extension (h : Mode K q f) (hk : Pointed K) :
    angularExtension (angularPart f) = Polar.lift (-q) f := by
  funext x
  by_cases hx : x = 0
  · rw [hx,angularExtension,dite_eq_left rfl,Polar.lift,h.zero _ hk.zero,mul_zero]
  rw [angular_off _ hx]
  change f (‖x‖⁻¹ • x) = ‖x‖^(-q)*f x
  rw [h.homogeneous _ (by positivity),Real.rpow_neg_eq_inv_rpow]

theorem Mode.recover (h : Mode K q f) (hk : Pointed K) :
    homogeneousLift q (angularPart f) = f := by
  funext x
  rw [homogeneousLift,h.extension hk,Polar.lift,Polar.lift]
  by_cases hx : x = 0
  · rw [hx,h.zero _ hk.zero,mul_zero,mul_zero]
  rw [← mul_assoc,← Real.rpow_add (norm_pos_iff.mpr hx),add_neg_cancel,Real.rpow_zero,one_mul]

theorem Mode.restrict_nonzero (h : Mode K q f) (hk : Pointed K) :
    ∃ u, angularPart f u ≠ 0 := by
  obtain ⟨x,hx⟩ := h.nonzero
  have hz : x ≠ 0 := by rintro rfl; exact hx (h.zero _ hk.zero)
  refine ⟨direction x hz,fun hu ↦ hx ?_⟩
  have he := congrFun (h.recover hk) x
  rw [homogeneousLift,Polar.lift,angular_off _ hz,hu,mul_zero] at he
  exact he.symm

theorem Mode.dirichlet_of_harmonic (h : Mode K q f) (hk : Pointed K)
    (hh : HarmonicOnNhd f Kᶜ) : DirichletMode K (q*(q+(d:ℝ)-2)) (angularPart f) := by
  have hr (u : Directions d) (hu : u.val ∉ K) :
      ContDiffAt ℝ 2 (angularExtension (angularPart f)) u.val := by
    rw [h.extension hk]
    exact Polar.smooth_lift (direction_ne u) (hh _ hu).1 _
  refine ⟨h.cont.comp continuous_subtype_val,fun u hu ↦ h.zero _ hu,
    h.restrict_nonzero hk,hr,?_⟩
  intro u hu
  have hi := (angular_invariant (angularPart f)).laplacian
    (EuclideanSpace.basisFun (Fin d) ℝ) (direction_ne u) (hr u hu) q
  change Δ (homogeneousLift q (angularPart f)) u.val = _ at hi
  rw [h.recover hk,Fintype.card_fin,mem_sphere_zero_iff_norm.mp u.property,
    Real.one_rpow,one_pow,one_mul,one_mul,angular_unit] at hi
  rw [spherical_eq_ambient (hr u hu)]
  exact hi.symm.trans (hh _ hu).2.self_of_nhds

#print axioms Mode.dirichlet_of_harmonic
end
end KiwiLean.P5e.Cone.Mesh

import KiwiLean.P5e.PolarTangent
import KiwiLean.P5e.PolarScale
import KiwiLean.P5e.ConeDual

/-! Classical angular eigenfunctions: C² in the open spherical domain
and continuous with zero boundary data, extended by zero to the closed
forbidden directions. No sign assumption and no positivity requirement
on the spectral parameter enter this definition. -/
namespace KiwiLean.P5e.Cone.Mesh
open Metric Set Filter InnerProductSpace Laplacian KiwiLean.P5e.Squash
open scoped Topology Classical
noncomputable section

abbrev Directions (d : ℕ) := ↥(sphere (0 : EuclideanSpace ℝ (Fin d)) 1)

variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {φ : Directions d → ℝ} {a : ℝ}

theorem direction_ne (u : Directions d) : u.val ≠ 0 := by
  intro he
  have hh := mem_sphere_zero_iff_norm.mp u.property
  rw [he,norm_zero] at hh
  exact zero_ne_one hh

def direction (x : EuclideanSpace ℝ (Fin d)) (hx : x ≠ 0) : Directions d :=
  ⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩

theorem direction_restore (x : EuclideanSpace ℝ (Fin d)) (hx : x ≠ 0) :
    ‖x‖ • (direction x hx).val = x :=
  smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _

/-- Canonical radially constant extension, with an irrelevant zero value at the origin. -/
def angularExtension (φ : Directions d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :=
  if hx : x = 0 then 0 else φ (direction x hx)

theorem angular_off (φ : Directions d → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    angularExtension φ x = φ (direction x hx) := dite_eq_right hx

theorem angular_unit (φ : Directions d → ℝ) (u : Directions d) :
    angularExtension φ u.val = φ u := by
  rw [angular_off _ (direction_ne u)]
  apply congrArg φ
  apply Subtype.ext
  change ‖u.val‖⁻¹ • u.val = u.val
  rw [mem_sphere_zero_iff_norm.mp u.property,inv_one,one_smul]

theorem angular_invariant (φ : Directions d → ℝ) : Polar.Angular (angularExtension φ) := by
  intro r hr x
  by_cases hx : x = 0
  · rw [hx,smul_zero]
  have hy := smul_ne_zero hr.ne' hx
  rw [angular_off _ hy,angular_off _ hx]
  apply congrArg φ
  apply Subtype.ext
  change ‖r • x‖⁻¹ • (r • x) = ‖x‖⁻¹ • x
  rw [norm_smul,Real.norm_of_nonneg hr.le,mul_inv_rev,smul_smul,mul_assoc,
    inv_mul_cancel₀ hr.ne',mul_one]

/-- Spherical Laplace–Beltrami operator, as the trace of the tangential
Hessian of the radially constant extension. Projecting each vector of an
ambient orthonormal basis gives a Parseval frame on the tangent space. -/
def sphericalLaplacian (φ : Directions d → ℝ) (u : Directions d) :=
  Polar.tangentTrace (EuclideanSpace.basisFun (Fin d) ℝ) (angularExtension φ) u.val

theorem spherical_eq_ambient {u : Directions d}
    (hc : ContDiffAt ℝ 2 (angularExtension φ) u.val) :
    sphericalLaplacian φ u = Δ (angularExtension φ) u.val :=
  (angular_invariant φ).trace_eq _ hc

structure DirichletMode (K : Set (EuclideanSpace ℝ (Fin d))) (a : ℝ) (φ : Directions d → ℝ) : Prop where
  cont : Continuous φ
  zero : ∀ u : Directions d, u.val ∈ K → φ u = 0
  nonzero : ∃ u, φ u ≠ 0
  regular : ∀ u : Directions d, u.val ∉ K → ContDiffAt ℝ 2 (angularExtension φ) u.val
  eigen : ∀ u : Directions d, u.val ∉ K → sphericalLaplacian φ u + a*φ u = 0

def dirichletSpectrum (K : Set (EuclideanSpace ℝ (Fin d))) : Set ℝ :=
  {a | ∃ φ, DirichletMode K a φ}

theorem exterior_ne (hk : Pointed K) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ K) : x ≠ 0 := by
  rintro rfl
  exact hx hk.zero

theorem direction_exterior (hk : Pointed K) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ K) :
    (direction x (exterior_ne hk hx)).val ∉ K := by
  intro hu
  have hh := hk.smul ‖x‖ (norm_nonneg x) _ hu
  rw [direction_restore] at hh
  exact hx hh

theorem DirichletMode.smooth (h : DirichletMode K a φ)
    (hk : Pointed K) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ K) : ContDiffAt ℝ 2 (angularExtension φ) x := by
  have hr := norm_pos_iff.mpr (exterior_ne hk hx)
  let s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ ‖x‖⁻¹ • y
  have hi : ContDiffAt ℝ 2 id x := contDiffAt_id
  have hs : ContDiffAt ℝ 2 s x := hi.const_smul ‖x‖⁻¹
  have hh : ContDiffAt ℝ 2 (angularExtension φ) (s x) :=
    h.regular _ (direction_exterior hk hx)
  have he : angularExtension φ ∘ s = angularExtension φ :=
    funext ((angular_invariant φ) _ (inv_pos.mpr hr))
  rw [← he]
  exact hh.comp x hs

theorem DirichletMode.extended (h : DirichletMode K a φ)
    (hk : Pointed K) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ K) :
    ‖x‖^2 * Δ (angularExtension φ) x + a*angularExtension φ x = 0 := by
  have hx' := exterior_ne hk hx
  let u := direction x hx'
  have hu : u.val ∉ K := direction_exterior hk hx
  have hf : ContDiffAt ℝ 2 (angularExtension φ) (‖x‖ • u.val) := by
    rw [show ‖x‖ • u.val = x from direction_restore x hx']
    exact h.smooth hk hx
  have hg := (angular_invariant φ).laplace_scale (norm_pos_iff.mpr hx') (h.regular u hu) hf
  rw [show ‖x‖ • u.val = x from direction_restore x hx'] at hg
  rw [hg,angular_off _ hx',← spherical_eq_ambient (h.regular u hu)]
  exact h.eigen u hu

#print axioms spherical_eq_ambient
#print axioms DirichletMode.extended
end
end KiwiLean.P5e.Cone.Mesh

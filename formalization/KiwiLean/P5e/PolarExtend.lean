import KiwiLean.P5e.PolarSphere
import KiwiLean.P5e.PolarFormula
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Normed.Group.Bounded

/-! Any positive-degree homogeneous lift of a continuous angular
datum is continuous even at the apex. A classical eigenfunction lifts
to a Euclidean harmonic function at the corresponding degree. -/
namespace KiwiLean.P5e.Cone.Mesh
open Metric Set Filter InnerProductSpace Laplacian KiwiLean.P5e.Squash Real
open scoped Topology
noncomputable section

variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {φ : Directions d → ℝ} {a q : ℝ}

theorem angular_cont (h : Continuous φ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ContinuousAt (angularExtension φ) x := by
  let U := ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ
  let N (z : U) := direction z.val z.property
  have hn : Continuous N := by
    have hu : Continuous (fun z : U ↦ z.val) := continuous_subtype_val
    have hr : Continuous (fun z : U ↦ ‖z.val‖⁻¹) :=
      hu.norm.inv₀ (fun z ↦ norm_ne_zero_iff.mpr z.property)
    exact (hr.smul hu).subtype_mk _
  have he : U.domRestrict (angularExtension φ) = φ ∘ N :=
    funext (fun z ↦ angular_off _ z.property)
  have hc : ContinuousOn (angularExtension φ) U :=
    continuousOn_iff_continuous_domRestrict.mpr (he.symm ▸ h.comp hn)
  exact hc.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hx)

def homogeneousLift (q : ℝ) (φ : Directions d → ℝ) := Polar.lift q (angularExtension φ)

theorem lift_unit (q : ℝ) (φ : Directions d → ℝ) (u : Directions d) :
    homogeneousLift q φ u.val = φ u := by
  rw [homogeneousLift,Polar.lift,angular_unit,mem_sphere_zero_iff_norm.mp u.property,
    Real.one_rpow,one_mul]

theorem lift_smul (q : ℝ) (φ : Directions d → ℝ) {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin d)) :
    homogeneousLift q φ (r • x) = r^q * homogeneousLift q φ x := by
  unfold homogeneousLift Polar.lift
  rw [angular_invariant φ r hr,norm_smul,Real.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg _),mul_assoc]

theorem lift_cont (h : Continuous φ) (hq : 0 < q) :
    Continuous (homogeneousLift q φ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    let _ : CompactSpace (Directions d) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
    have he : homogeneousLift q φ 0 = 0 := by
      rw [homogeneousLift,Polar.lift,norm_zero,Real.zero_rpow hq.ne',zero_mul]
    rw [ContinuousAt,he]
    have hn : Tendsto (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) (𝓝 0) (𝓝 0) := tendsto_norm_zero
    have ht : Tendsto (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖^q * C) (𝓝 0) (𝓝 0) := by
      simpa only [zero_mul] using (hn.rpow_const_nhds_zero hq).mul_const C
    refine squeeze_zero_norm (fun z ↦ ?_) ht
    by_cases hz : z = 0
    · rw [hz,he,norm_zero,norm_zero,Real.zero_rpow hq.ne',zero_mul]
    rw [homogeneousLift,Polar.lift,angular_off _ hz,norm_mul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hC _ (mem_univ _)) (by positivity)
  exact (continuous_norm.continuousAt.rpow_const (Or.inr hq.le)).mul (angular_cont h hx)

theorem DirichletMode.lift_zero (h : DirichletMode K a φ) (hk : Pointed K)
    (q : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) : homogeneousLift q φ x = 0 := by
  rw [homogeneousLift,Polar.lift]
  by_cases hz : x = 0
  · rw [hz,angularExtension,dite_eq_left rfl,mul_zero]
  have hu : (direction x hz).val ∈ K := hk.smul _ (by positivity) x hx
  rw [angular_off _ hz,h.zero _ hu,mul_zero]

theorem DirichletMode.harmonic (h : DirichletMode K a φ) (hk : Pointed K)
    (ha : a = q*(q+(d:ℝ)-2)) :
    HarmonicOnNhd (homogeneousLift q φ) Kᶜ := by
  intro x hx
  refine ⟨Polar.smooth_lift (exterior_ne hk hx) (h.smooth hk hx) _,?_⟩
  filter_upwards [hk.closed.isOpen_compl.mem_nhds hx] with y hy
  change Δ (Polar.lift q (angularExtension φ)) y = 0
  rw [(angular_invariant φ).laplacian (EuclideanSpace.basisFun (Fin d) ℝ)
    (exterior_ne hk hy) (h.smooth hk hy),Fintype.card_fin,← ha,h.extended hk hy,mul_zero]

#print axioms lift_cont
#print axioms DirichletMode.harmonic
end
end KiwiLean.P5e.Cone.Mesh

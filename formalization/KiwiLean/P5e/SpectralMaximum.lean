import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Local maximum test by restriction to lines. Its application to the
Dirichlet problem for constant boundary data uses a quadratic barrier. -/
namespace KiwiLean.P5e.Cone.Mesh
open InnerProductSpace Laplacian Metric Filter
open scoped Topology
noncomputable section

private theorem second_nonpos {g : ℝ → ℝ} (hc : ContinuousAt g 0) (hm : IsLocalMax g 0) :
    deriv (deriv g) 0 ≤ 0 := by
  by_contra! h
  have hn := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  change ∀ᶠ t in 𝓝 0, g t ≤ g 0 at hm
  change ∀ᶠ t in 𝓝 0, g 0 ≤ g t at hn
  have he : g =ᶠ[𝓝 0] fun _ ↦ g 0 := by
    filter_upwards [hm,hn] with t ht ht'
    exact ht.antisymm ht'
  rw [he.deriv.deriv_eq,deriv_const',deriv_const] at h
  exact lt_irrefl _ h

variable {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}

private theorem direction_nonpos (hu : ContDiffAt ℝ 2 u x) (h : IsLocalMax u x)
    (v : EuclideanSpace ℝ (Fin d)) : iteratedFDeriv ℝ 2 u x ![v,v] ≤ 0 := by
  let a := fun t : ℝ ↦ x + t • v
  have ha (t : ℝ) : HasDerivAt a v t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const v).const_add x
  have hz : a 0 = x := by simp [a]
  have hu' : ContDiffAt ℝ 2 u (a 0) := by rwa [hz]
  have hm : IsLocalMax u (a 0) := by rwa [hz]
  have ht := second_nonpos (hu'.continuousAt.comp (ha 0).continuousAt)
    (hm.comp_continuous (ha 0).continuousAt)
  have he : deriv (u ∘ a) =ᶠ[𝓝 0] fun t ↦ fderiv ℝ u (a t) v := by
    filter_upwards [(ha 0).continuousAt.tendsto.eventually
      (hu'.eventually (by simp))] with t h₁
    exact ((h₁.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t (ha t)).deriv
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (le_of_eq one_add_one_eq_two)
  have hd := (h₁.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ha 0)
    hz.symm).clm_apply (hasDerivAt_const (0:ℝ) v)
  have he' : deriv (deriv (u ∘ a)) 0 = fderiv ℝ (fderiv ℝ u) x v v := by
    refine he.deriv_eq.trans ?_
    simpa only [map_zero,add_zero,Function.comp_apply] using hd.deriv
  rw [he'] at ht
  rw [iteratedFDeriv_two_apply]
  exact ht

theorem laplacian_nonpos_of_isLocalMax (hu : ContDiffAt ℝ 2 u x) (h : IsLocalMax u x) :
    Δ u x ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin d) ℝ)]
  exact Finset.sum_nonpos (fun _ _ ↦ direction_nonpos hu h _)

private theorem norm_sq_second (x v : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 2 (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖^2) x ![v,v] = 2*‖v‖^2 := by
  let J : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ
  have he : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖^2) = ⇑(J+J) := by
    funext z
    exact (fderiv_norm_sq_apply z).trans (two_smul ℕ (innerSL ℝ z))
  rw [iteratedFDeriv_two_apply,he,ContinuousLinearMap.fderiv]
  change inner ℝ v v + inner ℝ v v = 2*‖v‖^2
  rw [real_inner_self_eq_norm_sq,two_mul]

variable [Nonempty (Fin d)] {f : EuclideanSpace ℝ (Fin d) → ℝ} {r c : ℝ}

private theorem norm_sq_strict (x : EuclideanSpace ℝ (Fin d)) :
    0 < Δ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖^2) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  rw [norm_sq_second,OrthonormalBasis.norm_eq_one]
  norm_num

private theorem radial_upper (hr : 0 < r) (hf : Continuous f)
    (hl : HarmonicOnNhd f (ball 0 r)) (hb : ∀ x ∈ sphere 0 r, f x = c) : f 0 ≤ c := by
  by_contra! h
  let ε := (f 0-c)/(2*r^2)
  have hε : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  have hε' : ε * (2*r^2) = f 0-c := div_mul_cancel₀ _ (by positivity)
  let W := fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖^2
  have hw : ContDiff ℝ 2 W := contDiff_norm_sq ℝ
  let g := f + ε • W
  have hg : Continuous g := hf.add (hw.continuous.const_smul ε)
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).exists_isMaxOn
    ⟨0,mem_closedBall_self hr.le⟩ hg.continuousOn
  have hi : z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r := by
    rcases (mem_closedBall.mp hz).eq_or_lt with he|he
    · have h₀ : g 0 ≤ g z := hm (mem_closedBall_self hr.le)
      have hh := hb z (mem_sphere.mpr he)
      have he' : ‖z‖ = r := by rwa [dist_zero_right] at he
      simp only [g,W,Pi.add_apply,Pi.smul_apply,smul_eq_mul,norm_zero,zero_pow two_ne_zero,
        mul_zero,add_zero,hh,he'] at h₀
      linarith only [h,h₀,hε']
    exact he
  have hu := (hl z hi).1
  have hv : Δ f z = 0 := (hl z hi).2.self_of_nhds
  have hs : ContDiffAt ℝ 2 (ε • W) z := hw.contDiffAt.const_smul ε
  have ht := laplacian_nonpos_of_isLocalMax (u := f + ε • W) (hu.add hs)
    (hm.isLocalMax (closedBall_mem_nhds_of_mem hi))
  rw [hu.laplacian_add hs,hv,zero_add,laplacian_smul ε hw.contDiffAt,smul_eq_mul] at ht
  exact (mul_pos hε (norm_sq_strict z)).not_ge ht

theorem radial_maximum (hr : 0 < r) (hf : Continuous f)
    (hl : HarmonicOnNhd f (ball 0 r)) (hb : ∀ x ∈ sphere 0 r, f x = c) : f 0 = c := by
  have hn := radial_upper (f := -f) (c := -c) hr hf.neg hl.neg
    (fun z hz ↦ congrArg Neg.neg (hb z hz))
  exact le_antisymm (radial_upper hr hf hl hb) (neg_le_neg_iff.mp hn)

#print axioms laplacian_nonpos_of_isLocalMax
#print axioms radial_maximum
end
end KiwiLean.P5e.Cone.Mesh

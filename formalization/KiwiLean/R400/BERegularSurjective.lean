import KiwiLean.R400.UpperExtremal
import KiwiLean.R400.FixedPseudohyperbolicCenter
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Surjectivity of the regular reciprocal Joukowski coordinate

For u in the doubly slit plane, the square root of 1−u² with positive
real part yields the small solution u/(1+√(1−u²)). Only the inverse
function theorem is needed for continuity of the resulting inverse.
-/

namespace KiwiLean.R400.BERegularSurjective

open Set Metric Complex Function Filter UpperExtremal FixedPseudohyperbolicCenter
open scoped Topology ComplexConjugate

noncomputable section

private theorem positive_root {u : ℂ} (hu : u ∈ doubleSlit) :
    ∃ a : ℂ, 0 < a.re ∧ a^2 = 1-u^2 := by
  obtain ⟨a, e⟩ := IsAlgClosed.exists_pow_nat_eq (1-u^2) (by decide : 0 < 2)
  have nz : a.re ≠ 0 := by
    intro z
    have r := congrArg Complex.re e
    have i := congrArg Complex.im e
    simp only [pow_two, mul_re, mul_im, sub_re, sub_im, one_re, one_im, z] at r i
    have un : u.re ≠ 0 := by
      intro hz
      rw [hz] at r
      nlinarith
    have ui : u.im = 0 := (mul_eq_zero.mp (show u.re*u.im = 0 by linarith)).resolve_left un
    have inside : -1 < u.re ∧ u.re < 1 := Or.resolve_left hu (not_not.mpr ui)
    rw [ui] at r
    nlinarith [mul_pos (sub_pos.mpr inside.2) (sub_pos.mpr inside.1)]
  rcases ne_iff_lt_or_gt.mp nz with neg | pos
  · exact ⟨-a, by rwa [neg_re, neg_pos], by rwa [neg_sq]⟩
  · exact ⟨a, pos, e⟩

theorem reciprocalJoukowski_surjOn : SurjOn reciprocalJoukowski unitDisk doubleSlit := by
  intro u hu
  obtain ⟨a, pos, eq⟩ := positive_root hu
  have bound : ‖u‖ < ‖1+a‖ := by
    have estimate : ‖u‖^2 ≤ 1 + ‖a‖^2 := by
      have sq : u^2 = 1-a^2 := by rw [eq, sub_sub_cancel]
      rw [← norm_pow, ← norm_pow, sq]
      simpa only [norm_one] using (norm_sub_le (1:ℂ) (a^2))
    have gain : 1 + ‖a‖^2 < ‖1+a‖^2 := by
      simp only [Complex.sq_norm, normSq_apply, add_re, add_im, one_re, one_im]
      nlinarith
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (estimate.trans_lt gain)
  have dn := norm_pos_iff.mp ((norm_nonneg _).trans_lt bound)
  let z := u/(1+a)
  have hz : ‖z‖ < 1 := by
    rw [show z = u/(1+a) from rfl, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr dn)).mpr bound
  have den : 1+z^2 ≠ 0 := by
    have n : ‖z^2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
    intro e
    have bad : z^2 = -1 := by linear_combination e
    simp [bad] at n
  refine ⟨z, hz, ?_⟩
  rw [reciprocalJoukowski, div_eq_iff den]
  unfold z
  field_simp [dn]
  linear_combination -u*eq

theorem regular_bij {μ : ℝ} (pos : 0 ≤ μ) (small : μ < 1) :
    BijOn (regularCoordinate μ) unitDisk doubleSlit := by
  refine ⟨regularCoordinate_mapsTo pos small, regularCoordinate_injOn pos small, ?_⟩
  have mu : ‖(μ:ℂ)‖ < 1 := by rwa [norm_real, Real.norm_eq_abs, abs_of_nonneg pos]
  have source : sourceShift μ = diskMove (-(μ:ℂ)) := by
    funext z
    simp [sourceShift, diskMove]
  intro y hy
  obtain ⟨z, hz, e⟩ := reciprocalJoukowski_surjOn hy
  refine ⟨diskMove (μ:ℂ) z, diskMove_norm_lt mu hz, ?_⟩
  rw [regularCoordinate, comp_apply, source, diskMove_inverse mu hz, e]

def undoRegular (μ : ℝ) : ℂ → ℂ := invFunOn (regularCoordinate μ) unitDisk

theorem undoRegular_cont {μ : ℝ} (pos : 0 ≤ μ) (small : μ < 1) :
    ContinuousOn (undoRegular μ) doubleSlit := by
  have bij := regular_bij pos small
  have left := bij.invOn_invFunOn.1
  have op : IsOpen unitDisk := isOpen_lt continuous_norm continuous_const
  intro y hy
  obtain ⟨x, hx, rfl⟩ := bij.surjOn hy
  let h := (analyticAt_regularCoordinate pos small hx).hasStrictDerivAt.hasStrictFDerivAt_equiv
    (deriv_regularCoordinate_ne_zero pos small hx)
  let e := h.toOpenPartialHomeomorph (regularCoordinate μ)
  have he : x ∈ e.source := h.mem_toOpenPartialHomeomorph_source
  have hi := e.continuousAt_symm (e.map_source he)
  have near : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ unitDisk :=
    hi.tendsto.eventually (op.eventually_mem (by rw [e.left_inv he]; exact hx))
  apply ContinuousAt.continuousWithinAt
  apply hi.congr
  filter_upwards [near, e.eventually_right_inverse (e.map_source he)] with z hz eq
  have inv : undoRegular μ (e (e.symm z)) = e.symm z := left hz
  rw [eq] at inv
  exact inv.symm

end
end KiwiLean.R400.BERegularSurjective

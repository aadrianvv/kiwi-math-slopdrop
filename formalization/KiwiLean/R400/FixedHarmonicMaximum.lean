module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section

/-!
# Weak maximum comparison for real harmonic functions on bounded sets

A local harmonic real part admits a holomorphic conjugate on a small
ball. The usual complex maximum modulus principle applied to its
exponential gives local constancy at a local maximum. A nonempty
positive maximum set of a bounded continuous extension would then
be both open and closed, contradicting the compactness of its closure.
No global choice of harmonic conjugate or connectedness of the domain
is needed.
-/

namespace KiwiLean.R400.FixedHarmonicMaximum

open Set Filter Metric InnerProductSpace
open scoped Topology
noncomputable section

private theorem harmonic_locally_constant_at_max {f : ℂ → ℝ} {z : ℂ}
    (hf : HarmonicAt f z) (maximal : IsLocalMax f z) :
    ∀ᶠ w in 𝓝 z, f w = f z := by
  have openH : IsOpen {w : ℂ | HarmonicAt f w} := isOpen_setOfPred_harmonicAt f
  obtain ⟨r, rp, inside⟩ := Metric.isOpen_iff.mp openH z hf
  obtain ⟨F, analyticF, reF⟩ :=
    InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (fun _ hw => inside hw)
  let g := fun w => Complex.exp (F w)
  have center : (F z).re = f z := reF (mem_ball_self rp)
  have hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w := by
    filter_upwards [ball_mem_nhds z rp] with w hw
    exact ((analyticF w hw).cexp).differentiableAt
  have mg : IsLocalMax (norm ∘ g) z := by
    filter_upwards [ball_mem_nhds z rp, maximal] with w hw hfw
    change ‖Complex.exp (F w)‖ ≤ ‖Complex.exp (F z)‖
    have val : (F w).re = f w := reF hw
    rw [Complex.norm_exp, Complex.norm_exp, val, center, Real.exp_le_exp]
    exact hfw
  have stable := Complex.norm_eventually_eq_of_isLocalMax hd mg
  filter_upwards [ball_mem_nhds z rp, stable] with w hw eq
  change ‖Complex.exp (F w)‖ = ‖Complex.exp (F z)‖ at eq
  have val : (F w).re = f w := reF hw
  rw [Complex.norm_exp, Complex.norm_exp, val, center, Real.exp_eq_exp] at eq
  exact eq

/-- Harmonic maximum comparison on a bounded open set for a continuous
real extension to its closure. -/
theorem harmonic_le_of_frontier_le {D : Set ℂ} (openD : IsOpen D)
    (bounded : Bornology.IsBounded D) {f : ℂ → ℝ} (analytic : HarmonicOnNhd f D)
    (cont : ContinuousOn f (closure D)) (boundary : ∀ w ∈ frontier D, f w ≤ 0)
    {z : ℂ} (hz : z ∈ D) : f z ≤ 0 := by
  by_contra! bad
  have compact : IsCompact (closure D) := bounded.isCompact_closure
  obtain ⟨m, hm, greatest⟩ := compact.exists_isMaxOn ⟨z, subset_closure hz⟩ cont
  have mPos : 0 < f m := bad.trans_le (greatest (subset_closure hz))
  let maxima : Set ℂ := closure D ∩ f ⁻¹' {f m}
  have closedMax : IsClosed maxima :=
    cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have inside : maxima ⊆ D := by
    intro w hw
    by_contra notIn
    have b : w ∈ frontier D := by
      rw [frontier, openD.interior_eq]
      exact ⟨hw.1, notIn⟩
    exact (not_lt_of_ge (boundary w b)) ((show f w = f m from hw.2).symm ▸ mPos)
  have openMax : IsOpen maxima := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have inD := inside hw
    have localMax : IsLocalMax f w := by
      filter_upwards [openD.mem_nhds inD] with u hu
      exact (greatest (subset_closure hu)).trans_eq (show f w = f m from hw.2).symm
    filter_upwards [openD.mem_nhds inD, harmonic_locally_constant_at_max (analytic w inD) localMax]
      with u hu equal
    exact ⟨subset_closure hu, equal.trans hw.2⟩
  have maxAll := IsClopen.eq_univ ⟨closedMax, openMax⟩ ⟨m, hm, rfl⟩
  have cmax : IsCompact maxima := compact.of_isClosed_subset closedMax inter_subset_left
  exact noncompact_univ ℂ (maxAll ▸ cmax)

end
end KiwiLean.R400.FixedHarmonicMaximum

module

public import KiwiLean.R192.AtomicGradientChangeOfVariables

@[expose] public section

/-! # The exceptional hyperplanes and their actual gradient image are null -/

namespace KiwiLean.R192.AtomicExceptionalImage

open MeasureTheory Set Matrix
open KiwiLean.R192.AtomicGaugeDerivatives KiwiLean.R192.AtomicGradientChangeOfVariables
open scoped ENNReal InnerProductSpace BigOperators
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def zeroStratum (a : ι → Vec n) (J : Finset ι) : Set (Vec n) :=
  {x | ∀ i, i ∈ J ↔ ⟪a i, x⟫_ℝ = 0}

theorem measurableSet_zeroStratum (a : ι → Vec n) (J : Finset ι) :
    MeasurableSet (zeroStratum a J) := by
  have he : zeroStratum a J = ⋂ i, {x : Vec n | i ∈ J ↔ ⟪a i, x⟫_ℝ = 0} := by
    ext x
    simp [zeroStratum]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  have hc : Continuous (fun x : Vec n => ⟪a i, x⟫_ℝ) := (innerSL ℝ (a i)).continuous
  by_cases hi : i ∈ J
  · simpa only [hi, true_iff] using
      (isClosed_eq hc continuous_const).measurableSet
  · simpa only [hi, false_iff] using
      (isOpen_ne_fun hc continuous_const).measurableSet

theorem hyperplane_null (a : Vec n) (ha : a ≠ 0) :
    volume {x : Vec n | ⟪a, x⟫_ℝ = 0} = 0 := by
  let L := (innerSL ℝ a).toLinearMap
  change volume (L.ker : Set (Vec n)) = 0
  apply Measure.addHaar_submodule volume L.ker
  intro h
  have hm : a ∈ L.ker := h.symm ▸ Submodule.mem_top
  exact ha (inner_self_eq_zero.mp (LinearMap.mem_ker.mp hm : ⟪a, a⟫_ℝ = 0))

omit [Fintype ι] [DecidableEq ι] in
theorem zeroStratum_null (a : ι → Vec n) (nonzero : ∀ i, a i ≠ 0)
    (J : Finset ι) (hJ : J.Nonempty) : volume (zeroStratum a J) = 0 := by
  obtain ⟨i, hi⟩ := hJ
  exact measure_mono_null (fun x hx => (hx i).mp hi) (hyperplane_null (a i) (nonzero i))

private def partialGradient (p : ℝ) (a : ι → Vec n) (J : Finset ι) (x : Vec n) : Vec n :=
  ∑ i ∈ Finset.univ.filter (fun i => i ∉ J), response p ⟪a i, x⟫_ℝ • a i

private def partialDeriv (p : ℝ) (a : ι → Vec n) (J : Finset ι) (x : Vec n) : Vec n →L[ℝ] Vec n :=
  ∑ i ∈ Finset.univ.filter (fun i => i ∉ J),
    ((p * (p - 1) * |⟪a i, x⟫_ℝ| ^ (p - 2)) • innerSL ℝ (a i)).smulRight (a i)

private theorem partialGradient_eq (p : ℝ) (a : ι → Vec n) (J : Finset ι)
    {x : Vec n} (hx : x ∈ zeroStratum a J) : gradient p a x = partialGradient p a J x := by
  unfold gradient partialGradient
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ J
  · simp [hi, (hx i).mp hi, response]
  · simp [hi]

private theorem gradient_fderivWithin_zeroStratum (p : ℝ) (a : ι → Vec n) (J : Finset ι)
    {x : Vec n} (hx : x ∈ zeroStratum a J) :
    HasFDerivWithinAt (gradient p a) (partialDeriv p a J x) (zeroStratum a J) x := by
  have hd : HasFDerivAt (partialGradient p a J) (partialDeriv p a J x) x := by
    unfold partialGradient partialDeriv
    apply HasFDerivAt.fun_sum
    intro i hi
    have hne : ⟪a i, x⟫_ℝ ≠ 0 := (fun he => (Finset.mem_filter.mp hi).2 ((hx i).mpr he))
    exact ((response_hasDerivAt (p := p) hne).comp_hasFDerivAt x
      (innerSL ℝ (a i)).hasFDerivAt).smul_const (a i)
  exact hd.hasFDerivWithinAt.congr' (fun _ hz => partialGradient_eq p a J hz) hx

theorem gradient_image_zeroStratum_null (p : ℝ) (a : ι → Vec n) (nonzero : ∀ i, a i ≠ 0)
    (J : Finset ι) (hJ : J.Nonempty) : volume (gradient p a '' zeroStratum a J) = 0 := by
  apply le_antisymm _ bot_le
  have h := addHaar_image_le_lintegral_abs_det_fderiv volume (measurableSet_zeroStratum a J)
    (fun _ hx => gradient_fderivWithin_zeroStratum p a J hx)
  rw [Measure.restrict_eq_zero.mpr (zeroStratum_null a nonzero J hJ), lintegral_zero_measure] at h
  exact h

omit [DecidableEq ι] in
private theorem exceptional_subset (a : ι → Vec n) :
    (regularSet a)ᶜ ⊆ ⋃ J : {J : Finset ι // J.Nonempty}, zeroStratum a J.1 := by
  intro x hx
  have hx' : ∃ i, ⟪a i, x⟫_ℝ = 0 := by
    simpa [regularSet, not_forall] using hx
  let J := Finset.univ.filter (fun i => ⟪a i, x⟫_ℝ = 0)
  have hJ : J.Nonempty := by
    obtain ⟨i, hi⟩ := hx'
    exact ⟨i, by simp [J, hi]⟩
  refine mem_iUnion.mpr ⟨⟨J, hJ⟩, ?_⟩
  change ∀ i, i ∈ J ↔ ⟪a i, x⟫_ℝ = 0
  intro i
  simp [J]

omit [DecidableEq ι] in
theorem exceptional_null (a : ι → Vec n) (nonzero : ∀ i, a i ≠ 0) :
    volume (regularSet a)ᶜ = 0 :=
  measure_mono_null (exceptional_subset a)
    (measure_iUnion_null (fun J => zeroStratum_null a nonzero J.1 J.2))

theorem gradient_image_exceptional_null (p : ℝ) (a : ι → Vec n) (nonzero : ∀ i, a i ≠ 0) :
    volume (gradient p a '' (regularSet a)ᶜ) = 0 := by
  have h : gradient p a '' (regularSet a)ᶜ ⊆
      ⋃ J : {J : Finset ι // J.Nonempty}, gradient p a '' zeroStratum a J.1 := by
    rw [← image_iUnion]
    exact image_mono (exceptional_subset a)
  exact measure_mono_null h (measure_iUnion_null (fun J =>
    gradient_image_zeroStratum_null p a nonzero J.1 J.2))

end
end KiwiLean.R192.AtomicExceptionalImage

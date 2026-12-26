import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # R405: Jordan curves in an irrational rotation domain

Inside an actual rotation coordinate, any invariant embedded topological circle is
one of the round level circles. The proof uses only forward invariance. The circle
cannot properly contain another Jordan circle: the one-dimensional antipodal
theorem rules out a continuous injective self-map missing even one point. -/

namespace KiwiLean.R405
open Set Function Complex

theorem circle_antipodal_value (f : Circle → ℝ) (hf : Continuous f) :
    ∃ z, f z = f (-z) := by
  let g : Circle → ℝ := fun z => f (-z)
  have hg : Continuous g := hf.comp continuous_neg
  rcases le_total (f 1) (f (-1)) with h | h
  · exact intermediate_value_univ₂ (a := 1) (b := -1) hf hg h (by simpa [g] using h)
  · exact intermediate_value_univ₂ (a := -1) (b := 1) hf hg (by simpa [g] using h) h

/-- An embedded copy of the circle cannot be a proper subset of the circle. -/
theorem circle_selfmap_surjective {f : Circle → Circle} (hf : Continuous f)
    (hi : Injective f) : Surjective f := by
  intro a
  by_contra hmiss
  let g : Circle → Circle := fun z => -(f z / a)
  have hgc : Continuous g := (hf.div' continuous_const).neg
  have hgi : Injective g := fun z w hzw =>
    hi (div_left_inj.mp (neg_inj.mp hzw))
  have hs : range (fun z => (g z : ℂ)) ⊆ Metric.sphere 0 1 := by
    rintro z ⟨w, rfl⟩
    exact (g w).property
  have hslit : range (fun z => (g z : ℂ)) ⊆ slitPlane :=
    (subset_slitPlane_iff_of_subset_sphere hs).2 (by
      rintro ⟨w, hw⟩
      have hh : g w = -1 := Circle.ext (by simpa using hw)
      have hh' : f w / a = 1 := neg_inj.mp hh
      exact hmiss ⟨w, div_eq_one.mp hh'⟩)
  have harg : Continuous (fun z => arg (g z : ℂ)) :=
    continuous_iff_continuousAt.2 fun z =>
      (continuousAt_arg (hslit (mem_range_self z))).comp
        (f := fun z' : Circle => (g z' : ℂ)) (continuous_subtype_val.comp hgc).continuousAt
  obtain ⟨z, hz⟩ := circle_antipodal_value _ harg
  exact Circle.neg_ne_self z ((hgi (Circle.injective_arg hz)).symm)

/-- Two embedded circles in a Hausdorff space, one contained in the other, coincide. -/
theorem jordan_range_eq_of_subset {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f q : Circle → Y} (hf : Continuous f) (hfi : Injective f) (hq : Continuous q)
    (hqi : Injective q) (h : range q ⊆ range f) : range q = range f := by
  let e := (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorph
  let j : Circle → range f := fun z => ⟨q z, h (mem_range_self z)⟩
  have hjc : Continuous j := hq.subtype_mk _
  have hji : Injective j := fun z w he => hqi (congrArg Subtype.val he)
  have hsur := circle_selfmap_surjective (e.symm.continuous.comp hjc) (e.symm.injective.comp hji)
  refine Subset.antisymm h ?_
  rintro y ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := hsur z
  have hj : j w = e z := by simpa using congrArg e hw
  exact ⟨w, congrArg Subtype.val hj⟩

/-- The nonnegative powers themselves are dense, with no inverse-invariance premise. -/
theorem dense_irrational_powers (t : ℝ) (ht : Irrational (t / (2 * Real.pi))) :
    DenseRange (fun n : ℕ => Circle.exp t ^ n) := by
  apply denseRange_zpow_iff_pow.mp
  have h := AddCircle.homeomorphCircle'.surjective.denseRange.comp
    (AddCircle.denseRange_zsmul_coe_iff.mpr ht) AddCircle.homeomorphCircle'.continuous
  convert h using 1
  funext n
  change Circle.exp t ^ n = AddCircle.homeomorphCircle' (n • (t : AddCircle (2 * Real.pi)))
  rw [← AddCircle.coe_zsmul, AddCircle.homeomorphCircle'_apply_mk, Circle.exp_zsmul]

/-- Every embedded invariant Jordan curve in the linearizing plane, punctured or
not, is a single positive radius level. -/
theorem irrational_rotation_jordan {f : Circle → ℂ} (hf : Continuous f) (hi : Injective f)
    (t : ℝ) (ht : Irrational (t / (2 * Real.pi)))
    (hrot : MapsTo (fun z : ℂ => (Circle.exp t : ℂ) * z) (range f) (range f)) :
    ∃ R : ℝ, 0 < R ∧ range f = Metric.sphere 0 R := by
  obtain ⟨z, hz⟩ : ∃ z, f z ≠ 0 := by
    by_contra! h
    exact Circle.neg_ne_self 1 (hi ((h (-1)).trans (h 1).symm))
  let q : Circle → ℂ := fun u => (u : ℂ) * f z
  have hq : Continuous q := continuous_subtype_val.mul continuous_const
  have hqi : Injective q := fun u v h => Circle.ext (mul_right_cancel₀ hz h)
  have hcl : IsClosed (range f) := (isCompact_range hf).isClosed
  have hall (u : Circle) : q u ∈ range f := by
    refine (dense_irrational_powers t ht).induction_on (p := fun v => q v ∈ range f) u (hcl.preimage hq) ?_
    intro n
    induction n with
    | zero => simp [q]
    | succ n ih =>
      have h := hrot ih
      simpa only [q, pow_succ', Circle.coe_mul, mul_assoc] using h
  have heq := jordan_range_eq_of_subset hf hi hq hqi (range_subset_iff.mpr hall)
  refine ⟨‖f z‖, norm_pos_iff.mpr hz, heq.symm.trans ?_⟩
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact mem_sphere_zero_iff_norm.mpr (by simp [q])
  · intro hy
    have hnorm := mem_sphere_zero_iff_norm.mp hy
    have hu : ‖y / f z‖ = 1 := by rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hz)]
    refine ⟨⟨y / f z, mem_sphere_zero_iff_norm.mpr hu⟩, ?_⟩
    exact div_mul_cancel₀ y hz

/-- In a Siegel or Herman coordinate the original Jordan curve is the full inverse
image of one positive radius level, not just contained in it. The coordinate may
land in an arbitrary subset of the plane. -/
theorem linearized_jordan_level {Y : Type*} [TopologicalSpace Y] {F : Y → Y}
    {c : Circle → Y} (hc : Continuous c) (hci : Injective c)
    {lin : Y → ℂ} (hl : Continuous lin) (hli : Injective lin)
    (t : ℝ) (ht : Irrational (t / (2 * Real.pi))) (hmap : MapsTo F (range c) (range c))
    (hconj : ∀ y ∈ range c, lin (F y) = (Circle.exp t : ℂ) * lin y) :
    ∃ R : ℝ, 0 < R ∧ range c = lin ⁻¹' Metric.sphere 0 R := by
  have hr : MapsTo (fun z : ℂ => (Circle.exp t : ℂ) * z) (range (lin ∘ c)) (range (lin ∘ c)) := by
    rintro z ⟨w, rfl⟩
    obtain ⟨v, hv⟩ := hmap (mem_range_self w)
    exact ⟨v, (congrArg lin hv).trans (hconj _ (mem_range_self w))⟩
  obtain ⟨R, hR, heq⟩ := irrational_rotation_jordan (hl.comp hc) (hli.comp hci) t ht hr
  refine ⟨R, hR, ?_⟩
  ext y
  rw [← heq]
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨z, rfl⟩
  · rintro ⟨z, hz⟩; exact ⟨z, hli hz⟩

#print axioms linearized_jordan_level
#print axioms circle_selfmap_surjective
#print axioms irrational_rotation_jordan
end KiwiLean.R405

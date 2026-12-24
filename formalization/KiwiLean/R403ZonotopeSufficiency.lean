import KiwiLean.R403CylinderBasis

/-! # R403: exponential Riesz bases on zonotopes in all dimensions d ≥ 2

The outer induction is on dimension, using the plane as the base case.
Within a dimension, add one generator at a time. The discrete difference
on the new body has as kernel the periodic functions, parametrized by
the resonant frequencies from the lower-dimensional projection. These
are adjoined to the off-resonance frequencies on the old body.

This is the classical sufficiency direction of Debernardi and Lev;
no necessity claim in dimension three or higher follows from this alone.
-/

set_option autoImplicit false

open Set Filter MeasureTheory Module
open scoped ENNReal lp Classical Topology Pointwise Real

noncomputable section
namespace KiwiLean.R403

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {v : E} {A Ω K : Set E} (μ : Measure E) [μ.IsAddHaarMeasure]

namespace Riesz

private def InDimension (d : ℕ) : Prop :=
  ∀ {D : Type u} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
    (ν : Measure D) [ν.IsAddHaarMeasure] {Z : Set D},
    finrank ℝ D = d → (interior Z).Nonempty → IsZonotope Z → HasExponentialBasis (ν.restrict Z)

set_option maxHeartbeats 650000 in
private theorem cylinder_step {d : ℕ} (ih : InDimension.{u} d)
    (hd : finrank ℝ E = d+1) (hv : v ≠ 0) (hA : IsCompact A) (ha : Convex ℝ A)
    (hz : IsZonotope A) (hΩ : IsCompact Ω) (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
    (h : Ω = A + segment ℝ (0:E) v)
    (hbase : (interior A).Nonempty → HasExponentialBasis (μ.restrict A)) :
    HasExponentialBasis (μ.restrict Ω) := by
  obtain ⟨l,e,hv'⟩ := generator_chart hv
  have hd' : finrank ℝ l.ker = d := by
    have hr := e.toLinearEquiv.finrank_eq
    rw [finrank_prod, Module.finrank_self, hd] at hr
    omega
  have hb : HasExponentialBasis (volume.restrict (baseSet e A)) :=
    ih volume hd' (base_open e hv' h hi) (zonotope_image (baseProjection e) hz)
  obtain ⟨Λ,t,S,hΛ,hs,ht⟩ := cylinder_basis e μ hv' hA hb
  let : Countable Λ := hΛ
  obtain ⟨C,hC,hsub⟩ := cylinder_bound e hA
  have hm := cylinder_measurable e hA
  have h₁ : ∀ᵐ x ∂μ.restrict Ω, ∃ n : ℤ, x+n • v ∈ cylinder e A :=
    (ae_restrict_mem hΩ.measurableSet).mono (to_cylinder e hv' h)
  have h₂ : ∀ᵐ x ∂μ.restrict (cylinder e A), ∃ n : ℤ, x+n • v ∈ Ω :=
    (ae_restrict_mem hm).mono (from_cylinder e hv' h)
  obtain ⟨U,hu,hinj,hker⟩ := periodic_basis hC hΩ hsub Subset.rfl hv hm
    hΩ.measurableSet h₁ h₂ (cylinder_unique e hv') hs ht
  have ho := overlap ha h
  apply lift_basis hA hΩ hv (fun x hx => ((ho x).mp hx).1) (fun x hx => ((ho x).mp hx).2)
    hu hinj
  · exact fun f => (step_iff_periodic hA.measurableSet hΩ.measurableSet hc ho f).trans (hker f)
  · by_cases hi' : (interior A).Nonempty
    · exact Or.inr ⟨hi', hbase hi'⟩
    · left
      have hnull := ha.addHaar_frontier μ
      rwa [frontier, hA.isClosed.closure_eq, not_nonempty_iff_eq_empty.mp hi', sdiff_empty] at hnull

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem translate_generator (p q : E) :
    segment ℝ p q = {p} + segment ℝ (0:E) (q-p) := by
  rw [segment_eq_image', segment_eq_image', Set.singleton_add, image_image]
  simp only [sub_zero, zero_add]

private theorem generators {d : ℕ} (ih : InDimension.{u} d) (hd : finrank ℝ E = d+1)
    (n : ℕ) (p q : Fin n → E) (c : E) :
    let A : Set E := {c} + ∑ i, segment ℝ (p i) (q i)
    IsCompact A ∧ Convex ℝ A ∧
      ((interior A).Nonempty → HasExponentialBasis (μ.restrict A)) := by
  induction n generalizing c with
  | zero =>
    let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hd]; omega : 0 < finrank ℝ E)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact ⟨isCompact_singleton, convex_singleton _,
      fun h => False.elim (by rw [interior_singleton] at h; exact not_nonempty_empty h)⟩
  | succ n prev =>
    let A := {c+p 0} + ∑ i : Fin n, segment ℝ (p i.succ) (q i.succ)
    let v := q 0 - p 0
    obtain ⟨ha,hc,hb⟩ := prev (fun i => p i.succ) (fun i => q i.succ) (c+p 0)
    have hz : IsZonotope A := translated_segments_zonotope _ _ _ _
    have he : {c} + ∑ i, segment ℝ (p i) (q i) = A + segment ℝ (0:E) v := by
      rw [Fin.sum_univ_succ, translate_generator (p 0) (q 0)]
      dsimp only [A, v]
      rw [← add_assoc, ← add_assoc, singleton_add_singleton, add_assoc,
        add_comm (segment ℝ (0:E) _), ← add_assoc]
    dsimp only
    rw [he]
    by_cases hv : v = 0
    · rw [hv, segment_same, singleton_zero, add_zero]
      exact ⟨ha,hc,hb⟩
    have hΩ : IsCompact (A + segment ℝ (0:E) v) := by
      apply ha.add
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    have hconv := hc.add (convex_segment (𝕜 := ℝ) (0:E) v)
    exact ⟨hΩ, hconv, fun hi => cylinder_step μ ih hd hv ha hc hz hΩ hconv hi rfl hb⟩

private theorem dim_induction (d : ℕ) (hd : 2 ≤ d) : InDimension.{u} d := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro D _ _ _ _ _ ν _ Z hd hi hz
    exact exponentialBasis_of_planar_zonotope ν hd hi hz
  | succ d _ ih =>
    intro D _ _ _ _ _ ν _ Z hd hi hz
    obtain ⟨n,p,q,rfl⟩ := hz
    have h := generators ν ih hd n p q 0
    rw [singleton_zero, zero_add] at h
    exact h.2.2 hi

end Riesz

/-- Zonotope sufficiency, independent of the facet necessity argument.
In particular the basis exists for every three-dimensional zonotope
with nonempty interior. -/
theorem exponentialBasis_of_zonotope (hd : 2 ≤ finrank ℝ E)
    (hi : (interior K).Nonempty) (hz : IsZonotope K) :
    HasExponentialBasis (μ.restrict K) :=
  Riesz.dim_induction _ hd μ rfl hi hz

end KiwiLean.R403

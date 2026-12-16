import KiwiLean.R403GlobalExchange

/-!
# R403: measurable spectral sections and bounded lifts

Strong measurability is derived from the given scalar spectral measures.
For an orthogonal projection Q we express the squared distance to y
using only ‖Q(x−y)‖², ‖Qy‖² and ‖y‖². Countably many open balls suffice.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403

section Measurability

variable {E L H : Type*} [MeasurableSpace E] [MeasurableSpace L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : Set E → H →L[ℂ] H}

lemma projection_distance {Q : H →L[ℂ] H} (hq : IsStarProjection Q) (x y : H) :
    dist (Q x) y ^ 2 = ‖Q (x - y)‖ ^ 2 + ‖y‖ ^ 2 - ‖Q y‖ ^ 2 := by
  have he : ⟪Q x, Q y⟫ = ⟪Q x, y⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hq.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hq.isIdempotentElem.eq,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hq.isSelfAdjoint.star_eq]
  rw [dist_eq_norm, map_sub, norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), he]
  ring

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma stronglyMeasurable_of_dist [SeparableSpace H] {f : L → H}
    (h : ∀ y, Measurable (fun s ↦ dist (f s) y ^ 2)) : StronglyMeasurable f := by
  let := borel H
  let : BorelSpace H := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro O ho
  choose r hr hb using fun x : O ↦ Metric.isOpen_iff.mp ho x x.property
  obtain ⟨T, ht, he⟩ := isOpen_iUnion_countable (fun x : O ↦ Metric.ball x.val (r x))
    (fun _ ↦ Metric.isOpen_ball)
  have he' : O = ⋃ x ∈ T, Metric.ball x.val (r x) := by
    rw [he]
    exact Subset.antisymm (fun x hx ↦ mem_iUnion.mpr
      ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩) (iUnion_subset hb)
  rw [he', preimage_iUnion₂]
  apply MeasurableSet.biUnion ht
  intro x _
  have hd : Measurable (fun s ↦ dist (f s) x.val) := by
    simpa only [Real.sqrt_sq dist_nonneg] using (h x.val).sqrt
  exact measurableSet_lt hd measurable_const

/-- Scalar spectral measures suffice; the operator-valued spectral measure
is not required to be norm-measurable. -/
theorem Spectral.measurable_column [SeparableSpace H]
    (hp : Spectral P) (hself : ∀ A, MeasurableSet A → IsSelfAdjoint (P A))
    {B : L → Set E} (hb : MeasurableSet {z : L × E | z.2 ∈ B z.1}) (x : H) :
    StronglyMeasurable (fun s ↦ P (B s) x) := by
  have hm (s : L) : MeasurableSet (B s) := measurable_prodMk_left hb
  have hnorm (z : H) : Measurable (fun s ↦ ‖P (B s) z‖ ^ 2) := by
    obtain ⟨σ, hfin, hs⟩ := hp.scalar z
    have he : (fun s ↦ ‖P (B s) z‖ ^ 2) = fun s ↦ (σ (B s)).toReal :=
      funext fun s ↦ (hs _ (hm s)).symm
    rw [he]
    exact (measurable_measure_prodMk_left (ν := σ) hb).ennreal_toReal
  apply stronglyMeasurable_of_dist
  intro y
  have hv (s : L) : IsStarProjection (P (B s)) :=
    ⟨hp.idempotent (hm s), hself _ (hm s)⟩
  simp_rw [projection_distance (hv _) x y]
  exact ((hnorm _).add measurable_const).sub (hnorm _)

end Measurability

namespace Trace

variable {L H : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma operator_norm_le_one {Q : H →L[ℂ] H} (hq : IsStarProjection Q) : ‖Q‖ ≤ 1 := by
  have he : ‖Q‖ = ‖Q‖ * ‖Q‖ := by
    rw [← CStarRing.norm_star_mul_self, hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq]
  nlinarith [sq_nonneg (‖Q‖ - 1)]

theorem lift_projections [SeparableSpace H] {Q : L → H →L[ℂ] H}
    (hp : ∀ s, IsStarProjection (Q s))
    (hm : ∀ x, StronglyMeasurable fun s ↦ Q s x) :
    ∃ T : EndSec L H, Acts T Q := by
  let := borel H
  let : BorelSpace H := ⟨rfl⟩
  have he := measurable_uncurry_of_continuous_of_measurable (u := fun x s ↦ Q s x)
    (fun s ↦ (Q s).continuous) (fun x ↦ (hm x).measurable)
  apply Acts.lift (c := 1)
  · intro f
    exact (he.comp ((Lp.stronglyMeasurable f).measurable.prodMk measurable_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun s x ↦ ((Q s).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (operator_norm_le_one (hp s)) (norm_nonneg _))

end Trace

namespace Slab

variable {E L ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ L] [Finite ι] (S : Slab E L ι)

lemma face_graph (b : ℝ) : MeasurableSet {z : L × E | z.2 ∈ S.face z.1 b} := by
  have hc : MeasurableSet {z : L × E | S.clear (S.tangent z.1 + z.2)} := by
    unfold clear
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦
      (isOpen_lt (show Continuous (fun z : L × E ↦ S.wall i (S.tangent z.1 + z.2))
        by fun_prop) continuous_const).measurableSet
  exact (isClosed_eq (S.height.continuous.comp continuous_snd) continuous_const).measurableSet.inter hc

omit [Finite ι] in
lemma center_graph (K : Set E) :
    MeasurableSet {z : L × E | z.2 ∈ cutoff K (S.base z.1)} := by
  exact isOpen_interior.measurableSet.preimage
    (show Continuous (fun z : L × E ↦ S.p + S.tangent z.1 + z.2) by fun_prop).measurable

end Slab

#print axioms Spectral.measurable_column
#print axioms Trace.lift_projections

end KiwiLean.R403

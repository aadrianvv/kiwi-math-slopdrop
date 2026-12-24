import KiwiLean.R403ColumnIntegral
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# R403 Part II §3: an averaging estimate with no row-size dependence

Test the Gram of the integrated row against that row itself in the first
slot. The second slot is linear, so (6) bounds it by a single integral.
For translates, (7) is the conjugation formula for bounded columns.
-/
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403
local notation "adj" => ContinuousLinearMap.adjoint

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ColumnSystem F H} {U : ℝ → H →L[ℂ] H} {V : ℝ → F →L[ℂ] F}
    {ι : Type*} [Fintype ι]

theorem ColumnSystem.Row.cost_integral (s : C.Seeds)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (r : C.Row ι) (q : Ω → C.Row ι) {k : Ω → ℂ} {b : Ω → ℝ}
    (hs : ∀ i, r.a i = ∫ t, k t • (q t).a i ∂μ)
    (hi : ∀ i, Integrable (fun t ↦ k t • (q t).a i) μ)
    (hb : Integrable b μ) (hc : ∀ t, ‖k t‖ * (q t).cost ≤ b t) :
    r.cost ≤ ∫ t, b t ∂μ := by
  let G := fun t ↦ k t • r.gram (q t)
  have he (z : ι × ι) (t : Ω) : G t z = adj (r.A z.1) (k t • (q t).a z.2) := by
    rw [map_smul]; rfl
  have hg (z : ι × ι) : Integrable (fun t ↦ G t z) μ := by
    simp_rw [he]
    exact (adj (r.A z.1)).integrable_comp (hi z.2)
  have hgr : r.gram r = ∫ t, G t ∂μ := by
    ext z
    rw [eval_integral_piLp hg]
    change adj (r.A z.1) (r.a z.2) = _
    rw [hs, ← (adj _).integral_comp_comm (hi _)]
    simp_rw [he]
  have hle : r.cost ^ 2 ≤ (∫ t, b t ∂μ) * r.cost := by
    rw [r.cost_sq, hgr, ← integral_mul_const]
    apply norm_integral_le_of_norm_le (hb.mul_const _)
    refine Eventually.of_forall fun t ↦ ?_
    dsimp only [G]
    rw [norm_smul]
    calc
      _ ≤ ‖k t‖ * (r.cost * (q t).cost) :=
        mul_le_mul_of_nonneg_left (r.mixed (q t) s) (norm_nonneg _)
      _ = (‖k t‖ * (q t).cost) * r.cost := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hc t) r.cost_nonneg
  rcases r.cost_nonneg.eq_or_lt with hz | hp
  · rw [← hz]
    exact integral_nonneg fun t ↦ (mul_nonneg (norm_nonneg _) (q t).cost_nonneg).trans (hc t)
  rw [sq] at hle
  exact le_of_mul_le_mul_right hle hp

namespace Cotlar

omit [CompleteSpace H] in
lemma Flow.joint (h : Flow U) : Continuous (fun z : ℝ × H ↦ U z.1 z.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1 _ h.cont
  intro t
  let T : H →ₗᵢ[ℂ] H := ⟨(U t).toLinearMap, h.norm t⟩
  exact T.isometry.lipschitzWith

namespace Coaction
variable (h : Coaction C U V)
include h

omit [Fintype ι] in
def translated (r : C.Row ι) (t : ℝ) : C.Row ι where
  A i := U t ∘L r.A i ∘L V (-t)
  a i := U t (r.a i)
  pair i := h.move (r.pair i) t

theorem cost_translated (r : C.Row ι) (t : ℝ) :
    (h.translated r t).cost = r.cost := by
  have he (i j : ι) : adj ((h.translated r t).A i) ((h.translated r t).a j) =
      V t (adj (r.A i) (r.a j)) := by
    apply ext_inner_left ℂ
    intro f
    rw [ContinuousLinearMap.adjoint_inner_right, ← h.base.adj,
      ContinuousLinearMap.adjoint_inner_right]
    let T : H →ₗᵢ[ℂ] H := ⟨(U t).toLinearMap, h.outer.norm t⟩
    exact T.inner_map_map _ _
  unfold ColumnSystem.Row.cost
  congr 1
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro z _
  change ‖adj ((h.translated r t).A z.1) ((h.translated r t).a z.2)‖ ^ 2 =
    ‖adj (r.A z.1) (r.a z.2)‖ ^ 2
  rw [he, h.base.norm]

theorem smooth_pair (av : C.Integrates) {k : ℝ → ℂ} (hk : Integrable k)
    {A : F →L[ℂ] H} {a : H} (ha : C.pair A a) : ∃ B, C.pair B (smooth U k a) := by
  have hle (t : ℝ) (f : F) :
      ‖k t • (U t ∘L A ∘L V (-t)) f‖ ≤ ‖k t‖ * ‖A‖ * ‖f‖ := by
    rw [norm_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      h.outer.norm, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans (by rw [h.base.norm])) (norm_nonneg _)
  refine av (h.move ha) (hk.norm.mul_const ‖A‖) hle ?_ (h.outer.integrable hk a)
  intro f
  have hc : Continuous (fun t ↦ (U t ∘L A ∘L V (-t)) f) :=
    h.outer.joint.comp (continuous_id.prodMk
      (A.continuous.comp ((h.base.cont f).comp continuous_neg)))
  exact ((hk.norm.mul_const ‖A‖).mul_const ‖f‖).mono'
    (hk.aestronglyMeasurable.smul hc.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ hle t f)

omit [Fintype ι] in
theorem smooth_row (av : C.Integrates) {k : ℝ → ℂ} (hk : Integrable k)
    (r : C.Row ι) : ∃ p : C.Row ι, ∀ i, p.a i = smooth U k (r.a i) := by
  choose B hb using fun i ↦ h.smooth_pair av hk (r.pair i)
  exact ⟨⟨B,fun i ↦ smooth U k (r.a i),hb⟩, fun _ ↦ rfl⟩

theorem cost_smooth (s : C.Seeds) {k : ℝ → ℂ} (hk : Integrable k)
    (r p : C.Row ι) (he : ∀ i, p.a i = smooth U k (r.a i)) :
    p.cost ≤ (∫ t, ‖k t‖) * r.cost := by
  rw [← integral_mul_const]
  exact p.cost_integral s (h.translated r) (k := k) he (fun i ↦ h.outer.integrable hk _)
    (hk.norm.mul_const _) (fun t ↦ by rw [h.cost_translated])

#print axioms smooth_row
#print axioms cost_smooth
end Coaction
end Cotlar
end KiwiLean.R403

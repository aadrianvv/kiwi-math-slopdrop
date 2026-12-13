import KiwiLean.P5e.SpectralHaar
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! Compact parameter differentiation with only local control on the
spatial variable. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {x : E} {A : E → HaarGroup E → F} {B : E → HaarGroup E → E →L[ℝ] F}

def FieldOn (A : E → HaarGroup E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, ∀ T : HaarGroup E, ContinuousAt (Function.uncurry A) (x,T)

omit [NormedSpace ℝ F] in
theorem FieldOn.slice (h : FieldOn A s) (hx : x ∈ s) :
    Continuous (A x) := by
  rw [continuous_iff_continuousAt]
  intro T
  exact (h x hx T).comp (show ContinuousAt (fun U : HaarGroup E ↦ (x,U)) T by fun_prop)

omit [NormedSpace ℝ F] in
theorem FieldOn.bound (h : FieldOn A s) (hs : IsOpen s) (hx : x ∈ s) :
    ∃ r > 0, closedBall x r ⊆ s ∧ ∃ M : ℝ, ∀ y ∈ closedBall x r, ∀ T, ‖A y T‖ ≤ M := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
  have hc : ContinuousOn (Function.uncurry A) (closedBall x r ×ˢ univ) :=
    fun z hz ↦ (h z.1 (hb hz.1) z.2).continuousWithinAt
  obtain ⟨M,hM⟩ := ((isCompact_closedBall x r).prod isCompact_univ).bddAbove_image hc.norm
  exact ⟨r,hr,hb,M,fun y hy T ↦ hM (mem_image_of_mem _ (mk_mem_prod hy (mem_univ T)))⟩

theorem FieldOn.avg_cont (h : FieldOn A s) (hs : IsOpen s) :
    ContinuousOn (fun y ↦ ∫ T, A y T ∂rotations E) s := by
  intro x hx
  obtain ⟨r,hr,_,M,hM⟩ := h.bound hs hx
  apply ContinuousAt.continuousWithinAt
  refine continuousAt_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [hs.mem_nhds hx] with y hy using (h.slice hy).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds x hr] with y hy using ae_of_all _ (hM y hy)
  exact ae_of_all _ fun T ↦ ContinuousAt.comp (f := fun z : E ↦ (z,T)) (x := x)
    (h x hx T) (by fun_prop)

theorem FieldOn.avg_deriv [CompleteSpace F] (h : FieldOn A s) (h' : FieldOn B s)
    (hs : IsOpen s) (hd : ∀ y ∈ s, ∀ T, HasFDerivAt (fun z ↦ A z T) (B y T) y)
    (hx : x ∈ s) :
    HasFDerivAt (fun y ↦ ∫ T, A y T ∂rotations E) (∫ T, B x T ∂rotations E) x := by
  obtain ⟨r,hr,hb,M,hM⟩ := h'.bound hs hx
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := A) (F' := B)
    (bound := fun _ ↦ M) (closedBall_mem_nhds x hr) ?_
    ((h.slice hx).integrable_of_hasCompactSupport (.of_compactSpace _))
    (h'.slice hx).aestronglyMeasurable (ae_of_all _ fun T y hy ↦ hM y hy T)
    (integrable_const _) (ae_of_all _ fun T y hy ↦ hd y (hb hy) T)
  filter_upwards [hs.mem_nhds hx] with y hy using (h.slice hy).aestronglyMeasurable

theorem FieldOn.succ [CompleteSpace F] {m : ℕ∞ω} (hm : m ≠ ω)
    (h : FieldOn A s) (h' : FieldOn B s) (hs : IsOpen s)
    (hd : ∀ y ∈ s, ∀ T, HasFDerivAt (fun z ↦ A z T) (B y T) y)
    (hc : ContDiffOn ℝ m (fun y ↦ ∫ T, B y T ∂rotations E) s) :
    ContDiffOn ℝ (m+1) (fun y ↦ ∫ T, A y T ∂rotations E) s := by
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hs]
  refine ⟨fun y hy ↦ (h.avg_deriv h' hs hd hy).differentiableAt.differentiableWithinAt,
    fun he ↦ (hm he).elim, hc.congr (fun _ hy ↦ (h.avg_deriv h' hs hd hy).fderiv)⟩

#print axioms FieldOn.succ
end
end KiwiLean.P5e.Cone.Caps

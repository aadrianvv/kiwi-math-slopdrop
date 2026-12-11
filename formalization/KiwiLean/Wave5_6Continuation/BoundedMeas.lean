import KiwiLean.Wave5_6Continuation.ResolventMeromorphic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.UnitInterval

namespace KiwiLean.Wave5_6.Continuation
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
abbrev supSpace (X : Type*) := lp (fun _ : X => ℂ) ∞

def measSubmodule (X : Type*) [MeasurableSpace X] : Submodule ℂ (supSpace X) where
  carrier := {f | Measurable (fun x => f x)}
  zero_mem' := measurable_const
  add_mem' {_f _g} hf hg := hf.add hg
  smul_mem' _c _f hf := measurable_const.smul hf

abbrev BM (X : Type*) [MeasurableSpace X] := measSubmodule X

theorem measSubmodule_closed (X : Type*) [MeasurableSpace X] :
    IsClosed (measSubmodule X : Set (supSpace X)) := by
  apply IsSeqClosed.isClosed
  intro f g hF hL
  change Measurable (fun x => g x)
  apply measurable_of_tendsto_metrizable (fun n => hF n)
  apply tendsto_pi_nhds.mpr
  intro x
  let : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  exact ((lp.evalCLM ℂ (fun _ : X => ℂ) ∞ x).continuous.continuousAt).tendsto.comp hL

noncomputable instance (X : Type*) [MeasurableSpace X] : CompleteSpace (BM X) :=
  (measSubmodule_closed X).completeSpace_coe

theorem BM.measurable (f : BM X) : Measurable (fun x => f.val x) := f.property

theorem BM.bound (f : BM X) (x : X) : ‖f.val x‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero f.val x

def BM.ofBound (f : X → ℂ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : BM X :=
  ⟨⟨f,memℓp_infty ⟨C,by rintro _ ⟨x,rfl⟩; exact hC x⟩⟩,hf⟩

@[simp] theorem BM.ofBound_apply (f : X → ℂ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ x, ‖f x‖ ≤ C) (x : X) : (BM.ofBound f hf C hC).val x = f x := rfl

theorem BM.norm_le {f : BM X} {C : ℝ} (h₀ : 0 ≤ C) (h : ∀ x, ‖f.val x‖ ≤ C) :
    ‖f‖ ≤ C := lp.norm_le_of_forall_le h₀ h

theorem BM.ext {f g : BM X} (h : ∀ x, f.val x = g.val x) : f = g := by
  apply Subtype.ext
  exact lp.ext (funext h)

variable (μ : Measure Y) [IsProbabilityMeasure μ]

theorem integrable_kernel_slice {K : X × Y → ℂ} (hK : Measurable K)
    (hK1 : ∀ p, ‖K p‖ ≤ 1) {A : X × Y → Z} (hA : Measurable A) (f : BM Z) (x : X) :
    Integrable (fun y => K (x,y) * f.val (A (x,y))) μ := by
  have H (y) : ‖K (x,y) * f.val (A (x,y))‖ ≤ ‖f‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hK1 _) |>.trans (BM.bound f _)
  have he : Measurable (fun y : Y => (x,y)) := measurable_const.prodMk measurable_id
  exact Integrable.of_bound ((hK.comp he).mul ((BM.measurable f).comp (hA.comp he))).aestronglyMeasurable
    ‖f‖ (Eventually.of_forall H)

noncomputable def kernelValue (K : X × Y → ℂ) (A : X × Y → Z)
    (f : BM Z) (x : X) : ℂ := ∫ y, K (x,y) * f.val (A (x,y)) ∂μ

theorem kernelValue_measurable {K : X × Y → ℂ} (hK : Measurable K)
    {A : X × Y → Z} (hA : Measurable A) (f : BM Z) :
    Measurable (kernelValue μ K A f) :=
  ((hK.mul ((BM.measurable f).comp hA)).stronglyMeasurable.integral_prod_right').measurable

omit [MeasurableSpace X] in
theorem kernelValue_bound {K : X × Y → ℂ} (hK1 : ∀ p, ‖K p‖ ≤ 1)
    (A : X × Y → Z) (f : BM Z) (x : X) :
    ‖kernelValue μ K A f x‖ ≤ ‖f‖ := by
  have H (y) : ‖K (x,y) * f.val (A (x,y))‖ ≤ ‖f‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hK1 _) |>.trans (BM.bound f _)
  simpa [kernelValue] using norm_integral_le_of_norm_le_const (μ:=μ) (Eventually.of_forall H)

noncomputable def kernelOperator (K : X × Y → ℂ) (hK : Measurable K)
    (hK1 : ∀ p, ‖K p‖ ≤ 1) (A : X × Y → Z) (hA : Measurable A) : BM Z →L[ℂ] BM X :=
  let L : BM Z →ₗ[ℂ] BM X :=
    { toFun := fun f => BM.ofBound (kernelValue μ K A f) (kernelValue_measurable μ hK hA f) ‖f‖
        (kernelValue_bound μ hK1 A f)
      map_add' := by
        intro f g
        apply BM.ext
        intro x
        change (∫ y, K (x,y) * (f.val (A (x,y)) + g.val (A (x,y))) ∂μ) =
          (∫ y, K (x,y) * f.val (A (x,y)) ∂μ) + (∫ y, K (x,y) * g.val (A (x,y)) ∂μ)
        simp only [mul_add]
        exact integral_add (integrable_kernel_slice μ hK hK1 hA f x)
          (integrable_kernel_slice μ hK hK1 hA g x)
      map_smul' := by
        intro c f
        apply BM.ext
        intro x
        change (∫ y, K (x,y) * (c * f.val (A (x,y))) ∂μ) =
          c * (∫ y, K (x,y) * f.val (A (x,y)) ∂μ)
        simp_rw [mul_left_comm (K (_, _)) c]
        exact integral_const_mul _ _ }
  L.mkContinuous 1 (fun f => by simpa only [one_mul] using
    (BM.norm_le (f:=L f) (norm_nonneg f) (kernelValue_bound μ hK1 A f)))

theorem kernelOperator_apply (K : X × Y → ℂ) (hK : Measurable K)
    (hK1 : ∀ p, ‖K p‖ ≤ 1) (A : X × Y → Z) (hA : Measurable A) (f : BM Z) (x : X) :
    (kernelOperator μ K hK hK1 A hA f).val x = kernelValue μ K A f x := rfl

#print axioms kernelOperator
end
end KiwiLean.Wave5_6.Continuation

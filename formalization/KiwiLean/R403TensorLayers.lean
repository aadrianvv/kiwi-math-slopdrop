import KiwiLean.R403RieszBasis
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic.Ring

/-! # L² tensoring by a countable orthonormal basis

Only one factor needs an orthonormal basis. Slice-by-slice completeness
follows by testing against measurable rectangle indicators in the base.
-/

set_option autoImplicit false

open Set Filter MeasureTheory Module
open scoped ENNReal lp Classical Topology ComplexInnerProductSpace Real ComplexConjugate

noncomputable section
namespace KiwiLean.R403.Riesz


variable {X Y ι κ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

namespace Fibres


private theorem sq_int {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} (f : Lp ℂ 2 ρ) :
    Integrable (fun z => ‖f z‖ ^ 2) ρ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

private theorem pure_mem (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    MemLp (fun z : X × Y => f z.1 * g z.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm
    (((Lp.stronglyMeasurable f).comp_measurable measurable_fst).mul
      ((Lp.stronglyMeasurable g).comp_measurable measurable_snd)).aestronglyMeasurable).mpr
  simpa only [Function.comp_def, Pi.mul_apply, norm_mul, mul_pow] using (sq_int f).mul_prod (sq_int g)

def pure (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) := (pure_mem f g).toLp _

lemma pure_ae (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    ∀ᵐ z ∂μ.prod ν, pure f g z = f z.1 * g z.2 := (pure_mem f g).coeFn_toLp

section
variable [SFinite μ] [SFinite ν]

lemma pure_inner (f f' : Lp ℂ 2 μ) (g g' : Lp ℂ 2 ν) :
    ⟪pure f g, pure f' g'⟫ = ⟪f, f'⟫ * ⟪g, g'⟫ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [pure_ae f g, pure_ae f' g'] with z h h'
  simp only [h, h', RCLike.inner_apply', map_mul]
  ring

def layer (μ : Measure X) [SFinite μ] (g : Lp ℂ 2 ν) (hg : ‖g‖ = 1) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod ν) where
  toFun := fun f => pure f g
  map_add' := by
    intro f h
    apply Lp.ext
    filter_upwards [pure_ae (f+h) g, pure_ae f g, pure_ae h g,
      Lp.coeFn_add (pure f g) (pure h g), (Measure.quasiMeasurePreserving_fst (ν := ν)).ae (Lp.coeFn_add f h)] with z h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, Pi.add_apply, h₂, h₃, h₅, Pi.add_apply, add_mul]
  map_smul' := by
    intro r f
    apply Lp.ext
    filter_upwards [pure_ae (r • f) g, pure_ae f g, Lp.coeFn_smul r (pure f g),
      (Measure.quasiMeasurePreserving_fst (ν := ν)).ae (Lp.coeFn_smul r f)] with z h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₁, h₃, Pi.smul_apply, h₂, h₄, Pi.smul_apply, smul_mul_assoc]
  norm_map' := by
    intro f
    change ‖pure f g‖ = ‖f‖
    have hi : ⟪pure f g, pure f g⟫ = ⟪f,f⟫ := by
      rw [pure_inner, inner_self_eq_norm_sq_to_K g, hg, RCLike.ofReal_one, one_pow, mul_one]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hi])

def pieces (μ : Measure X) [SFinite μ] (b : HilbertBasis κ ℂ (Lp ℂ 2 ν)) (j : κ) :=
  layer μ (b j) (b.orthonormal.norm_eq_one j)

lemma pieces_orthogonal (μ : Measure X) [SFinite μ] (b : HilbertBasis κ ℂ (Lp ℂ 2 ν)) :
    OrthogonalFamily ℂ (fun _ : κ => Lp ℂ 2 μ) (pieces μ b) := by
  intro i j hij f g
  change ⟪pure f (b i), pure g (b j)⟫ = 0
  rw [pure_inner, b.orthonormal.inner_eq_zero hij, mul_zero]

end

variable [IsFiniteMeasure μ] [SFinite ν]

omit [SFinite ν] in
private theorem pair_integrable (g : Lp ℂ 2 ν) (u : Lp ℂ 2 (μ.prod ν)) :
    Integrable (fun z : X × Y => ⟪g z.2, u z⟫) (μ.prod ν) := by
  let f := Lp.const 2 μ (1 : ℂ)
  have he : ∀ᵐ x ∂μ, f x = 1 := Lp.coeFn_const 2 μ _
  refine (L2.integrable_inner (𝕜 := ℂ) (pure f g) u).congr ?_
  filter_upwards [pure_ae f g, (Measure.quasiMeasurePreserving_fst (ν := ν)).ae he]
    with z h h'
  rw [h, h', one_mul]

private theorem slice_vanishes (g : Lp ℂ 2 ν) (u : Lp ℂ 2 (μ.prod ν))
    (h : ∀ f : Lp ℂ 2 μ, ⟪pure f g, u⟫ = 0) :
    ∀ᵐ x ∂μ, (∫ y, ⟪g y, u (x,y)⟫ ∂ν) = 0 := by
  apply (pair_integrable g u).integral_prod_left.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro s hs hμ
  have hm := memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℂ) (Or.inr hμ.ne)
  let f := hm.toLp _
  have hf : ⇑f =ᵐ[μ] s.indicator (fun _ => (1 : ℂ)) := hm.coeFn_toLp
  have he := h f
  rw [L2.inner_def, integral_prod _ (L2.integrable_inner (𝕜 := ℂ) (pure f g) u)] at he
  rw [← he, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [hf, Measure.ae_ae_of_ae_prod (pure_ae f g)] with x hx h'
  by_cases hx' : x ∈ s
  · rw [indicator_of_mem hx']
    apply integral_congr_ae
    filter_upwards [h'] with y hy
    simp only [hy, hx, indicator_of_mem hx', one_mul]
  · rw [indicator_of_notMem hx']
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [h'] with y hy
    simp only [hy, hx, indicator_of_notMem hx', zero_mul, inner_zero_left, Pi.zero_apply]

theorem total [Countable κ] (b : HilbertBasis κ ℂ (Lp ℂ 2 ν)) (u : Lp ℂ 2 (μ.prod ν))
    (h : ∀ j, ∀ f : Lp ℂ 2 μ, ⟪pure f (b j), u⟫ = 0) :
    u = 0 := by
  have hh : ∀ᵐ x ∂μ, ∀ j, (∫ y, ⟪b j y, u (x,y)⟫ ∂ν) = 0 :=
    ae_all_iff.mpr fun j => slice_vanishes (b j) u (h j)
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero (μ := μ.prod ν) (E := ℂ) (p := 2)).symm
  change ∀ᵐ z ∂μ.prod ν, u z = 0
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (Lp.stronglyMeasurable u).measurable measurable_const)).mpr
  filter_upwards [hh, (sq_int u).prod_right_ae] with x hx hi
  have hm : MemLp (fun y => u (x,y)) 2 ν :=
    (memLp_two_iff_integrable_sq_norm
      ((Lp.stronglyMeasurable u).comp_measurable (measurable_const.prodMk
        measurable_id)).aestronglyMeasurable).mpr hi
  let v := hm.toLp _
  have hv : ⇑v =ᵐ[ν] (fun y => u (x,y)) := hm.coeFn_toLp
  have hz : v = 0 := by
    apply b.repr.injective
    rw [map_zero]
    refine lp.ext (funext fun j => ?_)
    change b.repr v j = 0
    rw [b.repr_apply_apply, L2.inner_def, ← hx j]
    apply integral_congr_ae
    filter_upwards [hv] with y he
    rw [he]
  rw [hz] at hv
  exact hv.symm.trans (Lp.coeFn_zero (μ := ν) (E := ℂ) (p := 2))

theorem hilbert_sum [Countable κ] (μ : Measure X) [IsFiniteMeasure μ]
    (b : HilbertBasis κ ℂ (Lp ℂ 2 ν)) :
    IsHilbertSum ℂ (fun _ : κ => Lp ℂ 2 μ) (pieces μ b) := by
  apply IsHilbertSum.mk (pieces_orthogonal μ b)
  rw [top_le_iff, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro u hu
  change u = 0
  apply total b
  intro j f
  apply (Submodule.mem_orthogonal _ _).mp hu
  apply Submodule.le_topologicalClosure
  exact le_iSup (fun i => (pieces μ b i).toLinearMap.range) j
    (show pure f (b j) ∈ (pieces μ b j).toLinearMap.range from ⟨f,rfl⟩)

end Fibres
end KiwiLean.R403.Riesz

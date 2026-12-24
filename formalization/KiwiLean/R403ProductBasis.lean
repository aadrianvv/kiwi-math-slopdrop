import KiwiLean.R403BlockSynthesis
import KiwiLean.R403TensorLayers
import KiwiLean.R403RieszTransport
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Ring

/-! # Tensor product with a unit-height Fourier series

A Riesz basis on an arbitrary base of finite measure is copied into
every height frequency. The resulting block synthesis is then pulled
back from the circle to a literal half-open interval.
-/

set_option autoImplicit false

open Set Filter MeasureTheory Module
open scoped ENNReal lp Classical Topology ComplexInnerProductSpace Real ComplexConjugate

noncomputable section
namespace KiwiLean.R403.Riesz


variable {X Y ι κ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

theorem product_synthesis [IsFiniteMeasure μ] [SFinite ν] [Countable κ]
    (S : ℓ²(ι, ℂ) ≃L[ℂ] Lp ℂ 2 μ) (b : HilbertBasis κ ℂ (Lp ℂ 2 ν)) :
    ∃ W : ℓ²(ι × κ, ℂ) ≃L[ℂ] Lp ℂ 2 (μ.prod ν), ∀ i j, ∀ᵐ z ∂μ.prod ν,
      W (impulse (i,j)) z = S (impulse i) z.1 * b j z.2 := by
  obtain ⟨B,hB⟩ := regroup (ι := ι) (κ := κ)
  let h := Fibres.hilbert_sum μ b
  refine ⟨(B.trans (blockEquiv S)).trans h.linearIsometryEquiv.symm.toContinuousLinearEquiv,
    fun i j => ?_⟩
  change ∀ᵐ z ∂μ.prod ν,
    h.linearIsometryEquiv.symm (blockEquiv S (B (impulse (i,j)))) z = _
  rw [hB, block_single, h.linearIsometryEquiv_symm_apply_single]
  exact Fibres.pure_ae (S (impulse i)) (b j)

/-- The extra angular factor from a height coordinate in (0,1]. -/
def mode (n : ℤ) (r : ℝ) : ℂ := Complex.exp (2 * (π : ℂ) * Complex.I * n * r)

lemma mode_one (n : ℤ) : mode n 1 = 1 := by
  rw [mode, Complex.ofReal_one, mul_one, mul_comm, Complex.exp_int_mul,
    Complex.exp_two_pi_mul_I, one_zpow]

private theorem wrap_interval :
    MeasurePreserving (fun x : ℝ => (x : UnitAddCircle)) (volume.restrict (Ioc 0 1))
      AddCircle.haarAddCircle := by
  simpa only [zero_add, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    using AddCircle.measurePreserving_mk 1 0

private theorem unwrap_interval :
    ∃ p : UnitAddCircle → ℝ, Measurable p ∧
      ∀ᵐ (x : ℝ) ∂volume.restrict (Ioc (0:ℝ) 1), p (x : UnitAddCircle) = x := by
  let e := AddCircle.measurableEquivIoc 1 0
  refine ⟨fun y => (e y).1, measurable_subtype_coe.comp e.measurable, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hm : x ∈ Ioc (0:ℝ) (0+1) := by simpa using hx
  exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hm⟩)

theorem cylinder_synthesis [IsFiniteMeasure μ] (S : ℓ²(ι, ℂ) ≃L[ℂ] Lp ℂ 2 μ) :
    ∃ W : ℓ²(ι × ℤ, ℂ) ≃L[ℂ] Lp ℂ 2 (μ.prod (volume.restrict (Ioc (0:ℝ) 1))),
      ∀ i j, ∀ᵐ z ∂μ.prod (volume.restrict (Ioc (0:ℝ) 1)),
        W (impulse (i,j)) z = S (impulse i) z.1 * mode j z.2 := by
  obtain ⟨W,hW⟩ := product_synthesis S (fourierBasis (T := 1))
  let q := fun z : X × ℝ => (z.1,(z.2 : UnitAddCircle))
  have hq : MeasurePreserving q (μ.prod (volume.restrict (Ioc 0 1)))
      (μ.prod AddCircle.haarAddCircle) := (MeasurePreserving.id μ).prod wrap_interval
  obtain ⟨p,hp,hi⟩ := unwrap_interval
  obtain ⟨U,hu⟩ := transport hq
    (p := fun z => (z.1,p z.2)) (measurable_fst.prodMk (hp.comp measurable_snd))
    ((Measure.quasiMeasurePreserving_snd (μ := μ)).ae hi |>.mono fun z hz => Prod.ext rfl hz)
  refine ⟨W.trans U, fun i j => ?_⟩
  have hc : ∀ᵐ y ∂AddCircle.haarAddCircle,
      fourierBasis (T := 1) j y = fourier j y := by
    rw [coe_fourierBasis]
    exact coeFn_fourierLp 2 j
  have he := hq.quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_snd (μ := μ)).ae hc)
  filter_upwards [hu (W (impulse (i,j))), hq.quasiMeasurePreserving.ae (hW i j), he]
    with z h₁ h₂ h₃
  change U (W (impulse (i,j))) z = _
  rw [h₁, h₂, h₃]
  simp [q, mode]

end KiwiLean.R403.Riesz

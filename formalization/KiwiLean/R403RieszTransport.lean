import KiwiLean.R403RieszBasis
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Exact L² transport for a change of coordinates

Measurable inverse maps on full-measure sets transport synthesis
isometrically. Two Haar normalizations on the same vector space give
equivalent L² norms, with the original representatives unchanged.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal lp Classical Topology

noncomputable section
namespace KiwiLean.R403.Riesz

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

theorem transport {q : X → Y} {p : Y → X} (hq : MeasurePreserving q μ ν)
    (hp : Measurable p) (h : ∀ᵐ x ∂μ, p (q x) = x) :
    ∃ U : Lp ℂ 2 ν ≃L[ℂ] Lp ℂ 2 μ, ∀ f, ⇑(U f) =ᵐ[μ] (fun x => f (q x)) := by
  have hm : MeasurePreserving p ν μ := by
    refine ⟨hp, ?_⟩
    rw [← hq.map_eq, Measure.map_map hp hq.measurable,
      Measure.map_congr (show p ∘ q =ᵐ[μ] id from h), Measure.map_id]
  let T : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ _ hq
  have ht (f : Lp ℂ 2 ν) : ⇑(T f) =ᵐ[μ] (fun x => f (q x)) :=
    Lp.coeFn_compMeasurePreserving f hq
  have hs : Function.Surjective T := by
    intro g
    let f := Lp.compMeasurePreserving _ hm g
    refine ⟨f, Lp.ext ?_⟩
    have he : ⇑f =ᵐ[ν] (fun y => g (p y)) := Lp.coeFn_compMeasurePreserving g hm
    filter_upwards [ht f, hq.quasiMeasurePreserving.ae he, h] with x hx hx' h'
    exact hx.trans (hx'.trans (congrArg (fun z => g z) h'))
  exact ⟨ContinuousLinearEquiv.ofBijective T.toContinuousLinearMap
    (LinearMap.ker_eq_bot.mpr T.injective) (LinearMap.range_eq_top.mpr hs), ht⟩

private theorem compare_L2 {ρ₁ ρ₂ : Measure X} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (h : ρ₂ ≤ c • ρ₁) :
    ∃ U : Lp ℂ 2 ρ₁ →L[ℂ] Lp ℂ 2 ρ₂, ∀ f, ⇑(U f) =ᵐ[ρ₂] f := by
  let R : Lp ℂ 2 ρ₁ →L[ℝ] Lp ℂ 2 ρ₂ := Lp.LpToLpOfMeasureLeSMul hc h
  have he (f : Lp ℂ 2 ρ₁) : ⇑(R f) =ᵐ[ρ₂] f := Lp.coeFn_LpToLpOfMeasureLeSMul hc h f
  let T : Lp ℂ 2 ρ₁ →ₗ[ℂ] Lp ℂ 2 ρ₂ := {
    toFun := R
    map_add' := R.map_add
    map_smul' := by
      intro r f
      have hh := (Measure.absolutelyContinuous_of_le_smul h).ae_eq (Lp.coeFn_smul r f)
      apply Lp.ext
      filter_upwards [he (r • f), he f, hh, Lp.coeFn_smul r (R f)] with x h₁ h₂ h₃ h₄
      rw [RingHom.id_apply, h₁, h₃, h₄, Pi.smul_apply, Pi.smul_apply, h₂] }
  exact ⟨T.mkContinuous ‖R‖ (fun f => R.le_opNorm f), he⟩

variable [NormedAddCommGroup X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]

private theorem haar_le (μ ν : Measure X) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (A : Set X) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ μ.restrict A ≤ c • ν.restrict A := by
  have h := Measure.isAddLeftInvariant_eq_smul μ ν
  refine ⟨↑(μ.addHaarScalarFactor ν), ENNReal.coe_ne_top, ?_⟩
  have he := congrArg (fun ρ : Measure X => ρ.restrict A) h
  rw [Measure.restrict_smul] at he
  exact he.le

theorem haar_transport (μ ν : Measure X) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (A : Set X) :
    ∃ U : Lp ℂ 2 (μ.restrict A) ≃L[ℂ] Lp ℂ 2 (ν.restrict A),
      ∀ f, ⇑(U f) =ᵐ[ν.restrict A] f := by
  obtain ⟨c, hc, h⟩ := haar_le ν μ A
  obtain ⟨d, hd, h'⟩ := haar_le μ ν A
  obtain ⟨P, hp⟩ := compare_L2 hc h
  obtain ⟨Q, hq⟩ := compare_L2 hd h'
  have hl : Function.LeftInverse Q P := fun f => Lp.ext
    ((hq _).trans ((Measure.absolutelyContinuous_of_le_smul h').ae_eq (hp f)))
  have hr : Function.RightInverse Q P := fun f => Lp.ext
    ((hp _).trans ((Measure.absolutelyContinuous_of_le_smul h).ae_eq (hq f)))
  exact ⟨ContinuousLinearEquiv.ofBijective P (LinearMap.ker_eq_bot.mpr hl.injective)
    (LinearMap.range_eq_top.mpr hr.surjective), hp⟩

theorem haar_ae (μ ν : Measure X) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (A : Set X) {p : X → Prop} (h : ∀ᵐ x ∂μ.restrict A, p x) : ∀ᵐ x ∂ν.restrict A, p x := by
  obtain ⟨_, _, h'⟩ := haar_le ν μ A
  exact (Measure.absolutelyContinuous_of_le_smul h').ae_le h

end KiwiLean.R403.Riesz


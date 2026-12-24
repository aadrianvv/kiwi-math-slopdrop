import KiwiLean.R403RieszTransport
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Tactic.Ring

/-! # The real-frequency lattice basis on a parallelogram

Pull mathlib's two-torus Fourier basis back through a half-open cell
and an arbitrary real-linear coordinate system. Riesz representation
expresses each dual lattice character as an inner-product exponential.
-/

set_option autoImplicit false

open Set Filter MeasureTheory UnitAddTorus
open scoped ENNReal lp Classical Topology

noncomputable section
namespace KiwiLean.R403.Riesz

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- Half-open unit square in the chosen coordinates. -/
def unitCell (a : Bool → ℝ) : Set (Bool → ℝ) :=
  {x | ∀ i, x i ∈ Ioc (a i) (a i + 1)}

theorem measurable_unitCell (a : Bool → ℝ) : MeasurableSet (unitCell a) :=
  MeasurableSet.univ_pi' fun _ => measurableSet_Ioc

private def wrap (x : Bool → ℝ) : UnitAddTorus Bool := fun i => x i

private theorem torus_cell (a : Bool → ℝ) :
    ∃ S : ℓ²(Bool → ℤ, ℂ) ≃L[ℂ] Lp ℂ 2 (volume.restrict (unitCell a)),
      ∀ n, ⇑(S (impulse n)) =ᵐ[volume.restrict (unitCell a)]
        (fun x => mFourier n (wrap x)) := by
  let p := fun y : UnitAddTorus Bool => (measurableEquivPiIoc a y).val
  have hp : MeasurePreserving p volume (volume.restrict (unitCell a)) :=
    (measurePreserving_subtype_coe (measurable_unitCell a)).comp
      (measurePreserving_equivPiIoc a)
  have hw : Measurable wrap := Measurable.of_eval
    (f := fun x : Bool → ℝ => (fun i => x i : UnitAddTorus Bool))
    (fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i))
  have hwp : wrap ∘ p = id := by
    funext y
    exact (measurableEquivPiIoc a).symm_apply_apply y
  have hq : MeasurePreserving wrap (volume.restrict (unitCell a)) volume := by
    refine ⟨hw, ?_⟩
    rw [← hp.map_eq, Measure.map_map hw hp.measurable, hwp, Measure.map_id]
  have hi : ∀ᵐ x ∂volume.restrict (unitCell a), p (wrap x) = x := by
    filter_upwards [ae_restrict_mem (measurable_unitCell a)] with x hx
    exact congrArg Subtype.val ((measurableEquivPiIoc a).apply_symm_apply ⟨x, hx⟩)
  obtain ⟨U, hu⟩ := transport hq hp.measurable hi
  let b := mFourierBasis (d := Bool)
  refine ⟨b.repr.symm.toContinuousLinearEquiv.trans U, fun n => ?_⟩
  have he : b.repr.symm (impulse n) = mFourierLp 2 n := by
    change b n = mFourierLp 2 n
    rw [show ⇑b = _ from coe_mFourierBasis]
  change ⇑(U (b.repr.symm (impulse n))) =ᵐ[volume.restrict (unitCell a)] _
  rw [he]
  exact (hu _).trans (hq.quasiMeasurePreserving.ae (coeFn_mFourierLp 2 n))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The actual half-open parallelogram, not a quotient space. -/
def tile (e : E ≃L[ℝ] (Bool → ℝ)) (a : Bool → ℝ) : Set E := e ⁻¹' unitCell a

private theorem dual_wave (e : E ≃L[ℝ] (Bool → ℝ)) (n : Bool → ℤ) :
    ∃ t : E, ∀ x, rieszWave t x = mFourier n (wrap (e x)) := by
  let f : Bool → E →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  let l := (2 * Real.pi * n true) • f true + (2 * Real.pi * n false) • f false
  refine ⟨(InnerProductSpace.toDual ℝ E).symm l, fun x => ?_⟩
  rw [rieszWave, InnerProductSpace.toDual_symm_apply]
  change Complex.exp (↑((2 * Real.pi * n true) * e x true +
    (2 * Real.pi * n false) * e x false) * Complex.I) =
      ∏ i : Bool, fourier (n i) (↑(e x i) : UnitAddCircle)
  rw [Fintype.prod_bool, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem measurable_tile (e : E ≃L[ℝ] (Bool → ℝ)) (a : Bool → ℝ) :
    MeasurableSet (tile e a) := (measurable_unitCell a).preimage e.continuous.measurable

/-- A resonant lattice basis: v is the unit step in the last coordinate. -/
theorem tile_basis (μ : Measure E) [μ.IsAddHaarMeasure] (e : E ≃L[ℝ] (Bool → ℝ))
    (a : Bool → ℝ) {v : E} (hv₀ : e v false = 0) (hv₁ : e v true = 1) :
    ∃ (t : (Bool → ℤ) → E) (S : ℓ²(Bool → ℤ, ℂ) ≃L[ℂ] Lp ℂ 2 (μ.restrict (tile e a))),
      Synthesizes S.toContinuousLinearMap t ∧ ∀ i, rieszWave (t i) v = 1 := by
  let ν := μ.map e
  let : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have hp : MeasurePreserving e μ ν := ⟨e.continuous.measurable, rfl⟩
  have hq : MeasurePreserving e (μ.restrict (tile e a)) (ν.restrict (unitCell a)) :=
    hp.restrict_preimage (measurable_unitCell a)
  obtain ⟨R, hr⟩ := transport hq e.symm.continuous.measurable
    (Eventually.of_forall fun x => e.symm_apply_apply x)
  obtain ⟨P, hp'⟩ := haar_transport volume ν (unitCell a)
  obtain ⟨B, hb⟩ := torus_cell a
  choose t ht using dual_wave e
  refine ⟨t, (B.trans P).trans R, fun i => ?_, fun i => ?_⟩
  · have h := (hp' (B (impulse i))).trans (haar_ae volume ν (unitCell a) (hb i))
    have hh := (hr (P (B (impulse i)))).trans (hq.quasiMeasurePreserving.ae h)
    exact hh.mono (fun x hx => hx.trans (ht i x).symm)
  · rw [ht]
    have he : wrap (e v) = 0 := by
      funext i
      cases i <;> simp [wrap, hv₀, hv₁]
    rw [he]
    simp [mFourier]

end KiwiLean.R403.Riesz


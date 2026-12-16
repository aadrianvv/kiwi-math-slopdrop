import KiwiLean.R400.FixedSchifferPeriodize
import KiwiLean.R400.FixedSchifferRectangleFourier
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The exact two-torus Fourier coefficient is the checked rectangle moment

Use the actual Haar-to-fundamental-cell formula and the
measure-preserving identification of two coordinates with ℝ².
The two negative frequencies turn into the literal axis kernels.
This is the bridge between the integration-by-parts bound and
the Fourier reconstruction used by the source solver.
-/

namespace KiwiLean.R400.FixedSchifferTorusMoment

open Complex Set MeasureTheory Function
open scoped Interval
open FixedSchifferPeriodize FixedSchifferTorusReadout
open FixedSchifferFourierWeight FixedSchifferAxisFourier FixedSchifferRectangleFourier
open UnitAddTorus
noncomputable section

private theorem negative_axis_product (n : ℤ × ℤ) (x y : ℝ) :
    mFourier (-(frequency n)) (torusClass x y)=axisKernel n.1 x*axisKernel n.2 y := by
  change (∏ j : Fin 2, fourier (-(frequency n j)) (torusClass x y j)) = _
  rw [Fin.prod_univ_two]
  change fourier (-n.1) (x:UnitAddCircle)*fourier (-n.2) (y:UnitAddCircle)=_
  rw [fourier_coe_apply,fourier_coe_apply]
  simp only [Int.cast_neg,ofReal_one,div_one,axisKernel,axisRate,twoPi,ofReal_mul,ofReal_ofNat]
  congr 1 <;> congr 1 <;> ring

theorem torus_coefficient_is_rectangle {a : ℝ} {f : ℝ→ℝ→ℂ}
    (cf : Continuous f.uncurry) (agree : MatchingSides a f) (n : ℤ × ℤ) :
    mFourierCoeff (periodize cf agree) (frequency n)=rectangleMoment n a (a+1) f := by
  let P := Ioc a (a+1)
  let E := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  let G : ℝ×ℝ→ℂ := fun p => axisKernel n.1 p.1*(axisKernel n.2 p.2*f p.1 p.2)
  have dom : {x : Fin 2→ℝ | ∀ i, x i∈Ioc a (a+1)}=E ⁻¹' (P ×ˢ P) := by
    ext x
    change (∀ i : Fin 2, x i∈P) ↔ (x 0∈P ∧ x 1∈P)
    constructor
    · intro h
      exact ⟨h 0,h 1⟩
    · rintro ⟨h0,h1⟩ i
      fin_cases i
      · exact h0
      · exact h1
  have gi : Continuous G :=
    ((continuous_axisKernel n.1).comp continuous_fst).mul
      (((continuous_axisKernel n.2).comp continuous_snd).mul cf)
  have normInt : IntegrableOn G (P ×ˢ P) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (gi.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have Emeasure := volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)
  have measurable : MeasurableSet (E ⁻¹' (P ×ˢ P)) :=
    E.measurable ((measurableSet_Ioc).prod measurableSet_Ioc)
  calc
    _ = ∫ x : Fin 2→ℝ in {x | ∀ i, x i∈Ioc a (a+1)},
        mFourier (-(frequency n)) (fun i => x i) • periodize cf agree (fun i => x i) :=
      mFourierCoeff_eq_integral (periodize cf agree) (frequency n) (fun _ => a)
    _ = ∫ x in E ⁻¹' (P ×ˢ P), G (E x) := by
      rw [dom]
      apply setIntegral_congr_fun measurable
      intro x hx
      have h0 : x 0∈Cell a := Ioc_subset_Icc_self hx.1
      have h1 : x 1∈Cell a := Ioc_subset_Icc_self hx.2
      have q : (fun i : Fin 2 => (x i:UnitAddCircle))=torusClass (x 0) (x 1) := by
        funext i
        fin_cases i <;> rfl
      change mFourier (-(frequency n)) (fun i => (x i:UnitAddCircle)) •
        periodize cf agree (fun i => (x i:UnitAddCircle))=G (E x)
      rw [q,negative_axis_product,periodize_cell_value cf agree h0 h1,smul_eq_mul]
      change (axisKernel n.1 (x 0)*axisKernel n.2 (x 1))*f (x 0) (x 1) =
        axisKernel n.1 (x 0)*(axisKernel n.2 (x 1)*f (x 0) (x 1))
      ring
    _ = ∫ z in P ×ˢ P, G z := Emeasure.setIntegral_preimage_emb E.measurableEmbedding G _
    _ = _ := by
      rw [Measure.volume_eq_prod,setIntegral_prod G normInt]
      unfold rectangleMoment
      have ab : a≤a+1 := by linarith
      simp_rw [intervalIntegral.integral_of_le ab]
      rfl

end
end KiwiLean.R400.FixedSchifferTorusMoment

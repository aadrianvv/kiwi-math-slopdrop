import KiwiLean.R007.UnitPatchObservation
import KiwiLean.R007.UnitPinnedBox
/-! The same positive pinned event controls every finite-window patch without a continuity assumption on a realization. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
include law in
theorem pinned_patch_minimum (s r : ℝ) {ι : Type} [Countable ι] (x : ι → ℝ)
    (hx : ∀ i, x i∈Icc 0 1) :
    P.real (pinnedNegative J) ≤ P.real {w | ∀ i, J (patchLoad s r (x i)) w ≤ -1} := by
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  obtain ⟨_,U,_,cU,_,hU,_⟩ := coupled_continuous_reference law 1
  filter_upwards [ae_all_iff.mpr (fun q : ℚ => hU _ (grid_mem zero_le_one q)),
    ae_all_iff.mpr (fun i => hU _ (hx i)),
    ae_all_iff.mpr (fun i => patch_observation (J:=J) s r (x i))] with w qeq ieq peq
  intro hw i
  have cuts : ∀ q : ℚ, U (grid 1 q) w + 1 ≤ 0 := by
    intro q;rw [← qeq q];linarith [(hw.1 q)]
  have all := (grid_test zero_le_one (Y:=fun y => U y w + 1) ((cU w).2.add continuous_const)).mp cuts
  have L : J beginNoise w ≤ 0 := (hw.2 false).2
  have R : J (endNoise 1) w ≤ 0 := (hw.2 true).2
  have hp (s y : ℝ) : 0 ≤ shrink s * exp y := mul_nonneg (sqrt_nonneg _) (exp_pos _).le
  change J (patchLoad s r (x i)) w ≤ -1
  rw [peq i,ieq i]
  linarith only [all _ (hx i),mul_nonpos_of_nonneg_of_nonpos (hp s (-(x i)/2)) L,
    mul_nonpos_of_nonneg_of_nonpos (hp r (-(1-x i)/2)) R]


#print axioms pinned_patch_minimum
end KiwiLean.R007.Gaussian

import KiwiLean.R404.RingFourFaults
import Mathlib.MeasureTheory.Measure.Real
/-! # Eight faults in two colors, without assuming independence -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set MeasureTheory
theorem two_four_prices {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    (W B:Fin 4→Set Ω) (flip:Ω→Ω) {ep:ℝ} (pos:0<ep)
    (w:∀i,μ.real (W i)<(ep/2)/8) (b:∀i,μ.real (flip ⁻¹' B i)<(ep/2)/8) :
    μ.real ((⋃i,W i) ∪ flip ⁻¹' (⋃i,B i))<ep := by
  have one : μ.real (⋃i,W i)<ep/2 :=
    (measureReal_iUnion_fintype_le ..).trans_lt (four_faults_lt (half_pos pos) w)
  have two : μ.real (flip ⁻¹' (⋃i,B i))<ep/2 := by
    rw [preimage_iUnion]
    exact (measureReal_iUnion_fintype_le ..).trans_lt (four_faults_lt (half_pos pos) b)
  exact (measureReal_union_le ..).trans_lt (by linarith only [one,two] : _ < ep)
#print axioms two_four_prices
end KiwiLean.R404.RingTransfer

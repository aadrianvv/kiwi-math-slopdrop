import KiwiLean.P4a.Isonormal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Lightweight Gaussian open-support calculation. Kept separate from the OU operator and moving-average state reconstruction. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped NNReal ENNReal Topology
def stripL (z : Fin 2 → ℝ) : ℝ := ((z 0)-(z 1))/2
def stripR (z : Fin 2 → ℝ) : ℝ := ((z 0)+(z 1))/2
private theorem pin_read_pos (b : (Fin 2 → ℝ) → ℝ) (cont : Continuous b) {l r : ℝ} (hlr : l<r)
    (exists_point : ∃ z, z 0 < 0 ∧ b z = (l+r)/2) :
    0 < ((noise (Fin 2)).restrict (({z : (Fin 2 → ℝ) | z 0 < 0}))) (b ⁻¹' Icc l r) := by
  let : (gaussianReal 0 1).IsOpenPosMeasure := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  let : (noise (Fin 2)).IsOpenPosMeasure := by unfold noise; rw [Measure.infinitePi_eq_pi]; infer_instance
  let U := (b ⁻¹' Ioo l r) ∩ ({z : (Fin 2 → ℝ) | z 0 < 0})
  have negopen : IsOpen (({z : (Fin 2 → ℝ) | z 0 < 0})) := isOpen_lt (continuous_apply 0) continuous_const
  have op : IsOpen U := (isOpen_Ioo.preimage cont).inter negopen
  obtain ⟨z,hz,hv⟩ := exists_point
  have ne : U.Nonempty := ⟨z,⟨by change b z ∈ Ioo l r;rw [hv];constructor <;> linarith,hz⟩⟩
  rw [Measure.restrict_apply (cont.measurable measurableSet_Icc)]
  exact (op.measure_pos _ ne).trans_le (measure_mono (inter_subset_inter_left _ (preimage_mono Ioo_subset_Icc_self)))
theorem linear_left_strip_pos {l r : ℝ} (h : l<r) :
    0 < ((noise (Fin 2)).restrict (({z : (Fin 2 → ℝ) | z 0 < 0}))) (stripL ⁻¹' Icc l r) := by
  apply pin_read_pos stripL (by unfold stripL;fun_prop) h
  refine ⟨![-1,-1-(l+r)],by norm_num,?_⟩
  simp [stripL]
theorem linear_right_strip_pos {l r : ℝ} (h : l<r) :
    0 < ((noise (Fin 2)).restrict (({z : (Fin 2 → ℝ) | z 0 < 0}))) (stripR ⁻¹' Icc l r) := by
  apply pin_read_pos stripR (by unfold stripR;fun_prop) h
  refine ⟨![-1,1+(l+r)],by norm_num,?_⟩
  simp [stripR]

#print axioms linear_left_strip_pos
#print axioms linear_right_strip_pos
end KiwiLean.R007.Gaussian

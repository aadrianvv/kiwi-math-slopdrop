import KiwiLean.R007.PinReadouts
/-! Every nonempty projection interval has positive Gaussian mass even after restricting the position to the negative half-space. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped NNReal ENNReal Topology

private theorem pin_read_pos (b : State → ℝ) (cont : Continuous b) {l r : ℝ} (hlr : l<r)
    (exists_point : ∃ z, z 0 < 0 ∧ b z = (l+r)/2) :
    0 < ((noise (Fin 2)).restrict (({z : State | z 0 < 0}))) (b ⁻¹' Icc l r) := by
  let : (gaussianReal 0 1).IsOpenPosMeasure := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  let : (noise (Fin 2)).IsOpenPosMeasure := by unfold noise; rw [Measure.infinitePi_eq_pi]; infer_instance
  let U := (b ⁻¹' Ioo l r) ∩ ({z : State | z 0 < 0})
  have negopen : IsOpen (({z : State | z 0 < 0})) := isOpen_lt (continuous_apply 0) continuous_const
  have op : IsOpen U := (isOpen_Ioo.preimage cont).inter negopen
  obtain ⟨z,hz,hv⟩ := exists_point
  have ne : U.Nonempty := ⟨z,⟨by change b z ∈ Ioo l r;rw [hv];constructor <;> linarith,hz⟩⟩
  rw [Measure.restrict_apply (cont.measurable measurableSet_Icc)]
  exact (op.measure_pos _ ne).trans_le (measure_mono (inter_subset_inter_left _ (preimage_mono Ioo_subset_Icc_self)))
theorem left_projection_pos {l r : ℝ} (h : l<r) :
    0 < ((noise (Fin 2)).restrict (({z : State | z 0 < 0}))) (leftRead ⁻¹' Icc l r) := by
  apply pin_read_pos leftRead (by unfold leftRead;fun_prop) h
  refine ⟨![-1,-1-(l+r)],by norm_num,?_⟩
  simp [leftRead]
  ring
theorem right_projection_pos {l r : ℝ} (h : l<r) :
    0 < ((noise (Fin 2)).restrict (({z : State | z 0 < 0}))) (rightRead ⁻¹' Icc l r) := by
  apply pin_read_pos rightRead (by unfold rightRead;fun_prop) h
  refine ⟨![-1,1+(l+r)],by norm_num,?_⟩
  simp [rightRead]
  ring

#print axioms left_projection_pos
#print axioms right_projection_pos
end KiwiLean.R007.Gaussian

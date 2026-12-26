import KiwiLean.R007.PinGram
import KiwiLean.P4a.WindowGrid
/-! Identical joint laws of the state-pinned causal process and the
exterior-noise-pinned two-sided process, for all countable monitoring tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
def whiteFamily (T : ℝ) : ℚ ⊕ Bool → Gaussian.Driving :=
  Sum.elim (fun i => load (grid T i)) (exterior T)
def causalFamily (T : ℝ) : ℚ ⊕ Bool → KiwiLean.P4a.Driving :=
  Sum.elim (fun i => (hidden 0).load (grid T i)) (fun e => if e then rightPin T else leftPin 0)

theorem white_causal_gram {T : ℝ} (hT : 0 ≤ T) (i j : ℚ ⊕ Bool) :
    ⟪whiteFamily T i,whiteFamily T j⟫ = ⟪causalFamily T i,causalFamily T j⟫ := by
  have K (s : ℝ) (hs : s ∈ Icc 0 T) (e : Bool) :
      ⟪load s,exterior T e⟫ = ⟪(hidden 0).load s, if e then rightPin T else leftPin 0⟫ := by
    cases e
    · change ⟪load s,beginNoise⟫ = ⟪(hidden 0).load s,leftPin 0⟫
      rw [load_begin hs]
      simpa only [zero_add,ite_true] using (kernel_left_pin 0 hs.1 0).symm
    · simp only [exterior,ite_true]
      rw [load_end hs]
      simpa only [show s + (T-s) = T by ring,ite_true] using
        (kernel_right_pin s (sub_nonneg.mpr hs.2) 0).symm
  have E : ⟪beginNoise,endNoise T⟫ = ⟪leftPin 0,rightPin T⟫ := by
    have H := pins_orthogonal 0 hT
    rw [zero_add] at H
    exact (exteriors_orthogonal hT).trans H.symm
  rcases i with i|i <;> rcases j with j|j
  · change ⟪load (grid T i),load (grid T j)⟫ = ⟪(hidden 0).load (grid T i),(hidden 0).load (grid T j)⟫
    exact (load_inner _ _).trans (hidden_position _ _).symm
  · exact K _ (grid_mem hT i) j
  · have H := K _ (grid_mem hT j) i
    exact (real_inner_comm (load (grid T j)) (exterior T i)).trans
      (H.trans (real_inner_comm ((hidden 0).load (grid T j)) (if i then rightPin T else leftPin 0)).symm)
  · cases i <;> cases j
    · exact begin_energy.trans (left_pin_norm_sq 0).symm
    · exact E
    · exact (real_inner_comm beginNoise (endNoise T)).trans
        (E.trans (real_inner_comm (leftPin 0) (rightPin T)).symm)
    · exact (end_energy T).trans (right_pin_norm_sq T).symm

#print axioms white_causal_gram
end KiwiLean.R007.Gaussian

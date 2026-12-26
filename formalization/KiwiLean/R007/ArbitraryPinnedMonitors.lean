import KiwiLean.R007.PinGram
import KiwiLean.R007.JointGramLaw
/-! The two genuine pins have the correct joint law with *any* observations in the finite interval. In particular three separately clipped end/middle grids need not coincide with a single clipped rational grid. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
def whiteMonitorFamily {ι : Type} (T : ℝ) (s : ι → ℝ) : ι ⊕ Bool → Gaussian.Driving :=
  Sum.elim (fun i => load (s i)) (exterior T)
def causalMonitorFamily {ι : Type} (T : ℝ) (s : ι → ℝ) : ι ⊕ Bool → KiwiLean.P4a.Driving :=
  Sum.elim (fun i => (hidden 0).load (s i)) (fun e => if e then rightPin T else leftPin 0)

theorem white_causal_monitor_gram {ι : Type} {T : ℝ} (hT : 0 ≤ T) (s : ι → ℝ) (hs : ∀ i,s i∈Icc 0 T) (i j : ι ⊕ Bool) :
    ⟪whiteMonitorFamily T s i,whiteMonitorFamily T s j⟫ = ⟪causalMonitorFamily T s i,causalMonitorFamily T s j⟫ := by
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
  · change ⟪load (s i),load (s j)⟫ = ⟪(hidden 0).load (s i),(hidden 0).load (s j)⟫
    exact (load_inner _ _).trans (hidden_position _ _).symm
  · exact K _ (hs i) j
  · have H := K _ (hs j) i
    exact (real_inner_comm (load (s j)) (exterior T i)).trans
      (H.trans (real_inner_comm ((hidden 0).load (s j)) (if i then rightPin T else leftPin 0)).symm)
  · cases i <;> cases j
    · exact begin_energy.trans (left_pin_norm_sq 0).symm
    · exact E
    · exact (real_inner_comm beginNoise (endNoise T)).trans
        (E.trans (real_inner_comm (leftPin 0) (rightPin T)).symm)
    · exact (end_energy T).trans (right_pin_norm_sq T).symm


theorem white_causal_monitor_law {Ω Ω' ι : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {Q : Measure Ω'} {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} {I : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 Q)}
    (law : ∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u,HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) Q)
    {T : ℝ} (hT:0≤T) (s:ι→ℝ) (hs:∀ i,s i∈Icc 0 T) :
    IdentDistrib (fun w i=>J (whiteMonitorFamily T s i) w) (fun w i=>I (causalMonitorFamily T s i) w) P Q :=
  joint_gram_law law law' _ _ (white_causal_monitor_gram hT s hs)

#print axioms white_causal_monitor_law
end KiwiLean.R007.Gaussian

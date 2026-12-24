import KiwiLean.P4a.Isonormal
import Mathlib.Analysis.SpecialFunctions.Exp
/-! Unpack the independent comparison probability space and project one
component of a joint nonzero equivalent without carrying the full Perron
and sparse-observation proofs through the elaborator. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal Topology
theorem with_isonormal_witness (E:Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {p:Prop} (go:∀(Ω:Type) [MeasurableSpace Ω] (P:Measure Ω)
      [IsProbabilityMeasure P] (J:E →ₗᵢ[ℝ] (Lp ℝ 2 P)),
      (∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) → p) : p := by
  obtain ⟨Ω,m,P,hP,J,law⟩:=exists_family E
  exact @go Ω m P hP J law
theorem first_positive_amplitude {F G:ℝ→ℝ}
    (H:∃ θ C D:ℝ,0<θ ∧ 0<C ∧ 0<D ∧
      Tendsto (fun t=>exp (θ*t)*F t) atTop (𝓝 C) ∧ Tendsto (fun t=>exp (θ*t)*G t) atTop (𝓝 D) ∧
      Tendsto (fun t=>F t/G t) atTop (𝓝 (C/D))) :
    ∃ θ C:ℝ,0<θ ∧ 0<C ∧ Tendsto (fun t=>exp (θ*t)*F t) atTop (𝓝 C) := by
  obtain ⟨θ,C,_,ht,hc,_,H,_,_⟩:=H
  exact ⟨θ,C,ht,hc,H⟩
#print axioms with_isonormal_witness
#print axioms first_positive_amplitude
end KiwiLean.R007.Gaussian

import KiwiLean.R007.OrdinaryGaussianTerminalTilt
import KiwiLean.R007.SoftWindowBound
/-! Genuine finite logarithmic right endpoint on its true rare scale.
A negative excursion of size x costs exp(-x) times a fixed polynomial
in the soft wall height, uniformly in the length of the segment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal NNReal RealInnerProductSpace
theorem retained_negative_terminal_price {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {η:ℝ}(ep:0<η)(eh:η≤1/4):
    ∃ B α:ℝ,0<B ∧ 0≤α ∧ ∀{T:ℝ},1≤T→∀{ι:Type}[Countable ι](t:ι→ℝ)(_tm:∀i,t i∈Icc 0 T)
    {D:ℝ},0≤D→∀x:ℝ,
    let g:=fun i=>exp (-η*endDepth T (t i))
    let Z:=P.real {z|∀i,J (interior T (t i)) z≤0}
    let A:={z|∀i,J (interior T (t i)) z≤D*g i}
    P.real (A∩{z|J (interior T T) z≤-x})≤exp (1/2-x)*(B*(1+(D+2))^α*Z):=by
  obtain ⟨B,α,bp,ap,soft⟩:=finite_soft_polynomial law ep
  refine ⟨B,α,bp,ap,?_⟩
  intro T T1 ι _ t tm D d0 x g Z A
  let v:=interior T T
  have V:=terminal_variance_bound (by linarith only [T1]:0<T)
  have H:=terminal_tilt_price law v V.1 (fun i=>interior T (t i)) (fun i=>D*g i) x
  have inc:{z|∀i,J (interior T (t i)) z≤D*g i+⟪interior T (t i),v⟫}⊆
      {z|∀i,J (interior T (t i)) z≤(D+2)*g i}:=by
    intro z hz i
    exact (hz i).trans ((add_le_add (le_rfl (a:=D*g i)) (terminal_covariance_wall ep.le eh (tm i))).trans_eq (by ring))
  have C:=soft (D:=D+2) T1 (by linarith only [d0]) t (fun _=>0) tm (fun _=>le_rfl)
  simp only [zero_add] at C
  have a:exp (x-1/2)≤exp (x-‖v‖^2/2):=exp_le_exp.mpr (by linarith only [V.2])
  have out:exp (x-1/2)*P.real (A∩{z|J v z≤-x})≤B*(1+(D+2))^α*Z:=
    (((mul_le_mul_of_nonneg_right a measureReal_nonneg).trans H).trans (measureReal_mono inc (measure_ne_top P _))).trans C
  have div:=mul_le_mul_of_nonneg_left out (exp_pos (1/2-x)).le
  have eq:exp (1/2-x)*exp (x-1/2)=1:=by rw [←exp_add];simp
  simpa only [←mul_assoc,eq,one_mul] using div
#print axioms retained_negative_terminal_price
end KiwiLean.R007.Gaussian

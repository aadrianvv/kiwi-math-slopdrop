import KiwiLean.R007.NoiseVariance
import KiwiLean.R007.ContinuousReference

/-! A continuous finite-interval reference process and two independent
N(0,1/2) endpoint corrections, on precisely the same probability space. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4a.Isonormal
open scoped RealInnerProductSpace NNReal

theorem exterior_law {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
    {J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (T:ℝ) (i:Bool) : HasLaw ⇑(J (exterior T i)) (gaussianReal 0 (1/2)) P := by
  have E : ⟪exterior T i,exterior T i⟫=(1/2:ℝ):=by cases i;exact begin_energy;exact end_energy T
  have h : ‖exterior T i‖₊^2 = (1/2:ℝ≥0):=by
    apply NNReal.coe_injective
    simpa only [NNReal.coe_pow,coe_nnnorm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,
      ←real_inner_self_eq_norm_sq] using E
  simpa only [h] using law (exterior T i)

theorem coupled_continuous_reference {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
    {J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (T:ℝ) :
    ∃ B U:ℝ→Ω→ℝ,(∀t,Measurable (B t) ∧ Measurable (U t)) ∧
      (∀ω,Continuous (fun t=>B t ω) ∧ Continuous (fun t=>U t ω)) ∧
      (∀t,⇑(J (load t))=ᵐ[P] B t) ∧ (∀ t∈Icc 0 T,⇑(J (interior T t))=ᵐ[P] U t) ∧
      ∀ t ω,B t ω=U t ω+exp (-t/2)*J beginNoise ω+exp (-(T-t)/2)*J (endNoise T) ω := by
  obtain ⟨B,hB,cB,eB⟩:=continuous_white_field law
  let U:=fun t ω=>B t ω-exp (-t/2)*J beginNoise ω-exp (-(T-t)/2)*J (endNoise T) ω
  refine ⟨B,U,fun t=>⟨hB t,((hB t).sub ((eval_meas J _).const_mul _)).sub ((eval_meas J _).const_mul _)⟩,
    fun ω=>⟨cB ω,?_⟩,eB,?_,?_⟩
  · dsimp [U]
    fun_prop (disch:=exact cB ω)
  · intro t ht
    filter_upwards [eB t,split_observation J ht] with ω hb hx
    dsimp [U]
    linarith
  · intro t ω
    dsimp [U]
    ring

#print axioms exterior_law
#print axioms coupled_continuous_reference
end KiwiLean.R007.Gaussian

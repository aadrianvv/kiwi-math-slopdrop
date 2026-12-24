import KiwiLean.R007.ActualSoftCapLimit
import KiwiLean.R007.CanonicalPersistenceRate
import KiwiLean.R007.PositiveGridReference
import KiwiLean.R007.PhysicalPowerPair
import KiwiLean.R007.PhysicalSoftLaw
/-! All-real physical cutoffs, in the manuscript orientation and normalization:
for each nonnegative fixed soft-wall height there is a positive amplitude,
and the two-pair amplitude is exactly its square. One fixed strictly positive
persistence exponent works for all heights and all exponential decay constants. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology
theorem physical_soft_equivalents {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J:Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ (θ:ℝ) (U:ℝ→ℝ→Ω→ℝ),0<θ∧(∀T t,Measurable (U T t)) ∧ (∀T w,Continuous (fun t=>U T t w)) ∧
      (∀T t,(fun w=>(J (physicalLoad T t) w-J (whiteMirror (physicalLoad T t)) w)/sqrt 2)=ᵐ[P] U T t) ∧
      ∀D η:ℝ,0≤D→0<η→∃ d:ℝ,0<d ∧
        let A:=fun N:ℝ=>{w|∀x∈Icc 1 N,0≤U (log N) (log x) w+softProfile (log N) D η (log x)}
        Tendsto (fun N=>N^θ*P.real (A N)) atTop (𝓝 d) ∧
        Tendsto (fun N=>N^(2*θ)*(P.prod P).real (A N ×ˢ A N)) atTop (𝓝 (d^2)) := by
  choose U hm hc he using physical_continuous_reference law
  obtain ⟨θ,C,_,Cpos,hard,soft⟩:=actual_soft_prefactors law
  obtain ⟨θ',C',hp,cp,h'⟩:=positive_grid_reference law
  have eq:= (positive_prefactor_unique Cpos cp hard h').1
  refine ⟨θ,U,by rwa [eq],hm,hc,he,?_⟩
  intro D η d0 hη
  obtain ⟨d,hp,hd⟩:=soft D η d0 hη
  let Y:=fun T t w=>U T t w+softProfile T D η t
  refine ⟨d,hp,physical_power_pair Y (θ:=θ) (C:=d) (hd.congr' ?_)⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
  exact congrArg (fun z:ℝ≥0∞=>exp (θ*T)*z.toReal)
    (physical_shifted_path_mass law U hc he ht (softProfile T D η) (soft_profile_cont T D η)).symm
end KiwiLean.R007.Gaussian

import KiwiLean.R007.ActualSoftCapLimit
import KiwiLean.R007.CoupledReference
/-! Simultaneous all-real-time white-noise interpretation, on one probability
space, of every fixed positive soft persistence amplitude. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem continuum_soft_prefactors {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law : ∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ (θ:ℝ) (U:ℝ→ℝ→Ω→ℝ),0≤θ ∧ (∀T t,Measurable (U T t)) ∧ (∀T w, Continuous (fun t=>U T t w)) ∧
      (∀T t,t∈Icc 0 T→⇑(J (interior T t))=ᵐ[P] U T t) ∧
      ∀D η:ℝ,0≤D → 0<η → ∃ d:ℝ,0<d ∧
        Tendsto (fun T=>exp (θ*T)*P.real {w|∀t∈Icc 0 T,U T t w≤D*exp (-η*min t (T-t))}) atTop (𝓝 d) := by
  obtain ⟨θ,C,ht,hC,hh,H⟩:=actual_soft_prefactors law
  choose B U hm hc he hu s using coupled_continuous_reference law
  refine ⟨θ,U,ht,fun T t=>(hm T t).2,fun T w=>(hc T w).2,hu,?_⟩
  intro D η hD hη
  obtain ⟨d,hd,h⟩:=H D η hD hη
  refine ⟨d,hd,h.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  apply congrArg (fun z : ℝ=>exp (θ*T)*z)
  apply congrArg ENNReal.toReal;apply measure_congr
  filter_upwards [ae_all_iff.mpr (fun q:ℚ=>hu T (grid T q) (grid_mem hT q))] with w eq
  apply propext
  refine (forall_congr' (fun q=>by rw [eq q])).trans ?_
  simpa only [sub_nonpos,softProfile,endDepth] using
    (grid_test hT (Y:=fun y => U T y w-softProfile T D η y) (((hc T w).2).sub (soft_profile_cont T D η)))
#print axioms continuum_soft_prefactors
end KiwiLean.R007.Gaussian

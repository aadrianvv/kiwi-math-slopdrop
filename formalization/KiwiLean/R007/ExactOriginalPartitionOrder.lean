import KiwiLean.R007.ExactOrdinaryToRankedOrder
import KiwiLean.R007.OrdinaryGibbsPowerOrder
import KiwiLean.R007.ReferenceRatePositive
/-! Genuine sharp order for the actual uniform probabilities, with the
positive exponent of the killed Gaussian persistence reference. This
gives upper and lower constants, not yet convergence to a single
leading constant. No unproved partition or probability input. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open MeasureTheory ProbabilityTheory Filter Real Switch SideCLT BlockFourier BlockFourier.Temperature
open scoped ENNReal NNReal Topology

theorem fixed_size_order_at_actual_rate {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Gaussian.Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {θ D:ℝ}(hp:0≤θ)(dp:0<D)
    (rate:Tendsto (fun t=>exp (θ*t)*P.real {z|∀q:ℚ,J (Gaussian.interior t (KiwiLean.P4a.grid t q)) z≤0})
      atTop (𝓝 D)):
    PositiveOrder (fun n:ℕ=>(n:ℝ)^(θ/2)*(conjugateProbability n).toReal) ∧
    PositiveOrder (fun n:ℕ=>((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal):=by
  obtain ⟨l,u,lp,up,N,H⟩:=Gaussian.actual_gibbs_order_at J law dp rate
  apply original_partition_order_from_gibbs_order θ hp l u lp up
  filter_upwards [eventually_ge_atTop N] with d hd
  exact fun M p dm=>H hd p dm

theorem genuine_fixed_size_positive_order :
    ∃θ:ℝ,0<θ ∧ PositiveOrder (fun n:ℕ=>(n:ℝ)^(θ/2)*(conjugateProbability n).toReal) ∧
       PositiveOrder (fun n:ℕ=>((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal):=by
  obtain ⟨Ω,ms,P,prob,J,law⟩:=KiwiLean.P4a.Isonormal.exists_family Gaussian.Driving
  obtain ⟨Ω',ms',Q,prob',I,law'⟩:=KiwiLean.P4a.Isonormal.exists_family KiwiLean.P4a.Driving
  obtain ⟨θ,C,D,h,cp,_,rate,_,_⟩:=Gaussian.matched_positive_prefactors law law'
  exact ⟨θ,h,fixed_size_order_at_actual_rate J law h.le cp rate⟩
#print axioms genuine_fixed_size_positive_order
end KiwiLean.R007.PartitionSmooth

import KiwiLean.R404.Dec26SparseAllMeshLaw
import KiwiLean.R404.Dec26SimultaneousRedDecoder
/-! Genuine all-integer, not averaged, convergence for a joint original
sample once bounded physical perturbations of its test have vanishing
cost. A single ordinary red-room weak graph prior is sufficient; no
continuum *conditioned* graph law or independent resampling is assumed. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam GPSPlane.Cutoff.Moment.Corridor
open IntegerBags TopologicalSpace GPSPlane.CCKInterface
open KiwiLean.R398.Arm (critical)
open scoped Classical Topology
noncomputable section
variable {X Z E:Type*} [MetricSpace Z] [SecondCountableTopology Z]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem original_panel_law_from_red {I:Type}(F:I→ℕ→Set Config)
    (ν:Measure E)[IsProbabilityMeasure ν](compactify:(ℝ×ℝ)→X)(loops:ℕ→Config→E)(J:E→E)
    (native:ClippedPresentation (Z:=Z) mesh compactify loops J)
    (source:∀a b o:ℝ×ℝ,aboutKernel o a b→OrdinaryRedRoom ν loops a b)
    (supply:∀δ:ℝ,0<δ→Nonempty (WhitePanelSimulator (siteLaw critical) F δ))
    (ports:∀{δ:ℝ}(S:WhitePanelSimulator (siteLaw critical) F δ){η:ℝ},0<η→
      thinPortLoss (siteLaw critical) (fun j=>(S.pattern j).asOrdinary) η)
    (score:(I→Prop)→Prop)
    (shift:∀j:ℕ,∀η:ℝ,0<η→∀ᶠ n:ℕ in atTop,
       |(siteLaw critical).real {ω|score (fun i=>ω∈F i (n+j))}-
        (siteLaw critical).real {ω|score (fun i=>ω∈F i n)}|<η):
    ∃p:ℝ,Tendsto (fun n=>(siteLaw critical).real {ω|score (fun i=>ω∈F i n)}) atTop (𝓝 p):=by
  apply KiwiLean.R404.PhysicalMeshRecovery.limit_from_shift_and_multiples _ shift
  intro ε ep
  have third:0<ε/3:=by positivity
  obtain ⟨S⟩:=supply _ third
  obtain ⟨d,_,verdict,good⟩:=simultaneous_red_decoder S ν compactify loops J native source (ports S third)
     third.le third (show (0:ℝ)<1 by norm_num) (show (0:ℝ)<1 by norm_num)
  obtain ⟨v,lim⟩:=verdict score
  refine ⟨S.k,S.denominator,(fun n=>(siteLaw critical).real {ω|score (fun i=>S.softRead d i n ω)}),v,lim,?_⟩
  filter_upwards [good] with n cal
  have fee:=cal Set.univ (by simp) (fun _=>score)
  have allMass:(siteLaw critical).real (Set.univ:Set Config)=1:=by simp
  simp only [Set.univ_inter,allMass,div_one] at fee
  exact fee.trans (show ε/3+ε/3≤ε by linarith)

#print axioms original_panel_law_from_red
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams


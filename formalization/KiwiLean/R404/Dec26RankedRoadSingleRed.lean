import KiwiLean.R404.Dec26RankedRoadCalibratedPanel
import KiwiLean.R404.Dec26OrdinaryLiteralAllWidths

/-! A genuinely convergent positive-aperture finite panel: choose its
width vector once, before seeing any score, any annular center or the
conditioning event. It approximates the literal signed sharp reads
under the true original alternating disk conditions at EVERY mesh.
Only the unconditioned ordinary red weak graph is stochastic input;
the approximation of conditional scores itself uses no such prior. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead Arms Corridor TopologicalSpace CCKInterface
open KiwiLean.R398.Arm (critical)
open scoped Topology Classical
variable {X Z E:Type*} [MetricSpace Z] [SecondCountableTopology Z] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem ranked_panel_from_one_red {I:Type*}[Fintype I](Q:I→Query)(ν:Measure E)[IsProbabilityMeasure ν]
    (compactify:(ℝ×ℝ)→X)(loops:ℕ→Config→E)(J:E→E)
    (native:ClippedPresentation (Z:=Z) mesh compactify loops J)
    (source:∀a b o:ℝ×ℝ,aboutKernel o a b→OrdinaryRedRoom ν loops a b)
    {ρ η:ℝ}(ip:0<η)(thin:2*η<ρ)(k:ℕ){h ε:ℝ}(hp:0<h)(ep:0<ε):
    ∃d:I→ℝ,(∀i,0<d i ∧ d i<h) ∧ (∀score:(I→Bool)→Prop,∃x:ℝ,
      Tendsto (fun n=>(siteLaw critical).real {ω|score (fun i=>decide (ω∈(Q i).openAt (d i) (d i) n))}) atTop (𝓝 x)) ∧
     ∀ᶠ n:ℕ in atTop,∀A:Finset Site,A.card≤k→(∀i∈A,∀j∈A,i≠j→2*⌊3*ρ*mesh n⌋₊+1≤latticeDist i j)→
     ∀H:Set Config,genuineDiskRings (ρ*mesh n) ⌊η*mesh n⌋₊ A⊆H→∀score:Config→(I→Prop)→Prop,
       |(siteLaw critical).real (H∩{ω|score ω (fun i=>ω∈(Q i).hit n)})/(siteLaw critical).real H-
        (siteLaw critical).real (H∩{ω|score ω (fun i=>ω∈(Q i).openAt (d i) (d i) n)})/(siteLaw critical).real H|≤ε:=by
  obtain ⟨m,mp,good⟩:=((eventually_gt_atTop (0:ℕ)).and (ranked_panel_every_adaptive_width Q ip thin k ep)).exists
  have positive:(0:ℝ)<m:=by exact_mod_cast mp
  obtain ⟨d,sw,lim⟩:=literal_red_common_widths ν compactify loops J native source Q
    (lt_min hp (show 0<(1:ℝ)/m by positivity))
  refine ⟨d,fun i=>⟨(sw i).1,((sw i).2.trans_le (min_le_left ..))⟩,lim,?_⟩
  filter_upwards [good] with n pay
  intro A count sep H contains score
  exact pay A count sep H contains (fun _=>d) (fun _=>d) (fun _ i=>by
    have low: d i≤1/(m:ℝ):=(sw i).2.le.trans (min_le_right ..)
    exact ⟨(sw i).1,low,(sw i).1,low⟩) score

#print axioms ranked_panel_from_one_red
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end

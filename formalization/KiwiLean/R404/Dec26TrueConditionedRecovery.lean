import KiwiLean.R404.Dec26TrueMixedRecovery
import KiwiLean.R404.Dec26AnyConditionalSimulator
/-! Honest conditional readout on the original critical field. The
decoder is chosen before both the test and the conditioning event.
In particular its denominator and error can be reused on any finite
number of moving ring events of mass uniformly bounded away from zero. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam GPSPlane.Cutoff.Moment.Corridor
open scoped Classical Topology
noncomputable section

theorem actual_uniform_conditional_read {I:Type}[Fintype I](U:I→WhitePattern)(color:I→Bool)
    (μ:Measure Config)[IsFiniteMeasure μ]
    (one:∀c:ℕ→Site,Tendsto (fun n=>μ.real (cornerLoss (c n) 20 (n-1))) atTop (𝓝 0))
    (near:∀i,color i=false→WhiteApprox (U i).board (U i).source (U i).target μ)
    {ε c:ℝ}(ep:0<ε)(cp:0<c):
    ∃S:WhitePanelSimulator μ (fun i=>(U i).actual (color i)) (ε*c),
      ∀ᶠ n:ℕ in atTop,∀A:Set Config,c≤μ.real A→∀test:Config→(I→Prop)→Prop,
        |μ.real (A∩{ω|test ω (fun i=>ω∈(U i).actual (color i) (S.k*n))})/μ.real A-
         μ.real (A∩{ω|test ω (fun i=>S.decoded i n ω)})/μ.real A|≤ε:=by
  obtain ⟨S⟩:=actual_mixed_recovery U color μ one near (mul_pos ep cp)
  exact ⟨S,S.under_any_condition ep.le cp⟩

#print axioms actual_uniform_conditional_read
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

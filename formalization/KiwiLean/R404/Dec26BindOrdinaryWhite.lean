import KiwiLean.R404.Dec26SparsePositiveSource
import KiwiLean.R404.Dec26IntegerRoomQueries
/-! Bind the signed chart simulator's genuine observations to the
ordinary red-cluster lane. A simulator query on mesh n+1 is LITERALLY
an unchanged integer-room A-to-B connection of positive colour,
including endpoints touching the observation boundary. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam GPSPlane.Cutoff.Moment.Corridor
open scoped Classical Topology
noncomputable section

def WhitePattern.asOrdinary (U:WhitePattern):IntegerBags.Query:=
  ⟨U.board,U.source,U.target,true,U.proper,U.inside.1,U.inside.2,
    by obtain ⟨h,k⟩|⟨h,k⟩:=U.lengths.1
       · exact ⟨h.le,k.le⟩
       exact ⟨k.le,h.le⟩,
    by obtain ⟨h,k⟩|⟨h,k⟩:=U.lengths.2
       · exact ⟨h.le,k.le⟩
       exact ⟨k.le,h.le⟩,U.disjoint⟩

theorem WhitePattern.same_ordinary_sample (U:WhitePattern)(n:ℕ):
    U.asOrdinary.hit n=U.event (n+1):=rfl

/-- Only all-positive joint probabilities are needed here. -/
def OrdinaryWhitePrices (μ:Measure Config):Prop:=∀{I:Type}[Fintype I](Q:I→ IntegerBags.Query),
  (∀i,(Q i).colour=true) → ∃z:ℝ,Tendsto (fun n=>μ.real {ω|∀i,ω∈(Q i).hit n}) atTop (𝓝 z)

theorem white_prices_of_ordinary (μ:Measure Config)(red:OrdinaryWhitePrices μ):WhitePatternPrices μ:=by
  intro I _ U
  obtain ⟨z,ok⟩:=red (fun i=>(U i).asOrdinary) (fun _=>rfl)
  exact ⟨z,(tendsto_add_atTop_iff_nat 1).mp ok⟩

/-- Every mesh-independent finite Boolean combination of simulator inputs
is priced on the same raw iid field whenever the ordinary lane supplies
the corresponding joint decisions. -/
theorem simulator_decision_from_ordinary {I:Type}[Fintype I](μ:Measure Config)
    (U:I→ WhitePattern)(accept:(I→ Bool)→ Prop)
    (red:∃z:ℝ,Tendsto (fun n=>μ.real {ω|accept (fun i=>decide (ω∈(U i).asOrdinary.hit n))}) atTop (𝓝 z)):
    ∃z:ℝ,Tendsto (fun n=>μ.real {ω|accept (fun i=>decide (ω∈(U i).event n))}) atTop (𝓝 z):=by
  obtain ⟨z,ok⟩:=red
  exact ⟨z,(tendsto_add_atTop_iff_nat 1).mp ok⟩

#print axioms WhitePattern.same_ordinary_sample
#print axioms white_prices_of_ordinary
#print axioms simulator_decision_from_ordinary
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

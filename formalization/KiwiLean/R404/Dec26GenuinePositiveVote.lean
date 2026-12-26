import KiwiLean.R404.Dec26FixedFamilyVote
import KiwiLean.R404.Dec26PrimitiveSegmentRooms
import KiwiLean.R404.Dec26EligiblePositiveFormula
/-! Genuine finite observation footprint: every needed precursor query
reads only one (open) colour between DISJOINT flat banks in a fixed
directly dilated integer room. Formula shared across all magnifications.
No joint convergence is silently replaced by separate marginals. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam GPSPlane.Cutoff.Moment.Corridor
open scoped Classical Topology
noncomputable section

def baseEnabled (D P Q:Rect)(B f t:ℕ)(v:RealAtom D P Q B f t):Prop:=
  canRead (Frame.scaleRect D (baseMag f t)) (realCenter D P Q B f t) (2*t^9) 1 (t^8-1) v

theorem fixed_vote_from_genuine_positive (D P Q:Rect)(B f t:ℕ)
    (μ:ℕ→Measure Config)[∀n,IsFiniteMeasure (μ n)]
    (positive:∀G:Finset (RealAtom D P Q B f t),(∀i∈G,baseEnabled D P Q B f t i)→
      ∃z:ℝ,Tendsto (fun n=>(μ n).real (cylinder (fixedFamilyEvent D P Q B f t n) G ∅)) atTop (𝓝 z)):
    ∃z:ℝ,Tendsto (fun n=>(μ n).real {ω|fixedFamilyVote D P Q B f t n ω}) atTop (𝓝 z):=by
  let c:=realCenter D P Q B f t
  let s:=baseMag f t
  let ds:=Frame.scaleRect D s
  let ps:=Frame.scaleRect P s
  let qs:=Frame.scaleRect Q s
  let dsP:=realTip D P f t;let dsQ:=realTip D Q f t
  let prog:=fun T:RealAtom D P Q B f t→Prop=>
    readProgram ds ps qs c (2*t^9) 1 (t^8-1) (16*t^9+1+t^8) dsP dsQ T
  have invariant:∀ T,prog T↔prog (fun i=>baseEnabled D P Q B f t i ∧ T i):=
    fun T=>masked_program ds ps qs c _ _ _ _ dsP dsQ T
  let _ : Fintype (familyIndex D P Q B f t):=halfFinite .. 
  exact finite_formula_from_eligible μ (fixedFamilyEvent D P Q B f t)
    (fun n i=>atomEvent_measurable ds c (2*t^9) 1 n i) _ positive prog invariant

#print axioms fixed_vote_from_genuine_positive
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

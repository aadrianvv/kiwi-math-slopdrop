import KiwiLean.R404.Dec23GPSDyadicCount
import KiwiLean.R404.Dec23GPSHomogeneousZones

noncomputable section
open Real Set Function Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

def bill (a : ℝ) (p q : Bias) (i j n : ℕ) := (4/a)^n*
  normalized a p q 0 (n-3)*normalized a p q i (n-3)*normalized a p q (n+2) j

def finiteFee (p q:Bias):Prop:=∀{s S t T:ℕ},4*s≤S→1≤T→4*T<t→
    ((siteLaw p).prod (siteLaw q)).real {b:Config×Config|wildcard 0 s t b.1 b.2 ∧ ¬wildcard 0 S T b.1 (fun _=>false)} ≤
      ∑j:middleSites S T,shellFee p q j (2^idx j) s t

end KiwiLean.R404.Triangular.GPSLocal

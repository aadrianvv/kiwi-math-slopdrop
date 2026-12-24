import KiwiLean.R404.Dec24GPSActualCircleShield
import KiwiLean.R404.Dec23GPSCircleLocal
import KiwiLean.R398.ExteriorLaw

/-! A physical circle hit by a distant cluster is an actual finite exterior
colour test away from the absence of an open separating circuit. The deleted
spins are set closed, so the approximation is pointwise one-sided even when
no circuit exists. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Real Metric KiwiLean.R398.Arm Pivotal
open scoped Classical

def exteriorCircleTest (U : Set Site) (n : ℕ) (o : ℂ) (B : ℝ) (y : Site) :
    Set (exteriorCoordinates U n → Bool) :=
  {g | occupiedCircleGate o B (fun z => if h : z∈exteriorCoordinates U n then g ⟨z,h⟩ else false) y}

theorem exterior_circle_implies_original (U : Set Site) (n : ℕ) (o : ℂ) (B : ℝ)
    (w : Config) (y : Site) (h : project (exteriorCoordinates U n) w∈exteriorCircleTest U n o B y) :
    occupiedCircleGate o B w y := by
  obtain ⟨s,p,rim⟩ := h
  refine ⟨s,p.mono ?_,rim⟩
  intro z hz
  change (if h : z∈exteriorCoordinates U n then project _ w ⟨z,h⟩ else false)=true at hz
  split at hz
  · exact hz
  · contradiction

theorem circle_as_remote_record {U : Set Site} {n : ℕ} (o : ℂ) (B : ℝ) (y : Site)
    (central : dist (center y) o≤B) (all : circleReadBoard o B ⊆ U) {w : Config}
    (C : LatticeCycle) (sur : boxAround 0 n⊆C.inside 0)
    (white : C.vertices⊆openSites w) (outside : y∉C.inside 0)
    (room : ∀z∈C.inside 0,dist (center z) o+1<B) :
    occupiedCircleGate o B w y ↔ project (exteriorCoordinates U n) w∈exteriorCircleTest U n o B y := by
  let D := exteriorCoordinates U n
  let f : Config := fun z => if z∈boxAround 0 n then false else w z
  let g : Config := fun z => if h : z∈D then project D w ⟨z,h⟩ else false
  change occupiedCircleGate o B w y ↔ occupiedCircleGate o B g y
  have H := physical_gate_ignores_shield_interior C (v:=f) white
    (fun z h => by simp [f,show z∉boxAround 0 n from fun hz => h (sur hz)]) room outside
  refine H.trans (circle_gate_finite_spins o B central ?_)
  intro z hz
  have zu := all hz
  by_cases small : z ∈ boxAround 0 n
  · simp [f,g,D,exteriorCoordinates,small]
  · have d : z∈D := ⟨zu,small⟩
    simp [f,g,small,d,project]

#print axioms circle_as_remote_record
end KiwiLean.R404.Triangular.RecordCross
end

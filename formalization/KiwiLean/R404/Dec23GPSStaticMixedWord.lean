import KiwiLean.R404.Dec23GPSWildcardAnnulus

noncomputable section
open Real Set Function Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

def staticEvent (s t : ℕ) : Set Config := {w | ∃σ:Nolin.MixedWord 4,w∈Nolin.relaxedEvent σ s t}

theorem static_dom {S T:ℕ} (a:1≤S) (b:S+1<T) (w:Config) (h:wildcard 0 S T w (fun _=>false)):w∈staticEvent S T:=by
  obtain ⟨σ,word⟩:=static_mixed_bound a b h
  exact ⟨σ,by simpa only [show shiftConfig 0 w=w by funext z;simp [shiftConfig]] using word⟩
#print axioms static_dom
end KiwiLean.R404.Triangular.GPSLocal

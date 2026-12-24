import KiwiLean.R404.TriangularClockThreads

/-! Finite cyclic order of the four physical rays, independent of all winding and percolation estimates. -/
noncomputable section
open Real Set Function
open scoped BigOperators
namespace KiwiLean.R404.Triangular.GPSLocal
def bundleDir (d : Fin 4→Fin 6) (n : Fin 4) := d n+5

private def windows (d : Fin 4→Fin 6) (n m j k : Fin 4) : Prop :=
  bundleDir d j≤bundleDir d k ∧
  (((bundleDir d j≤bundleDir d n ∧ bundleDir d n<bundleDir d k) ∧ ¬(bundleDir d j≤bundleDir d m ∧ bundleDir d m<bundleDir d k)) ∨
    ((bundleDir d j≤bundleDir d m ∧ bundleDir d m<bundleDir d k) ∧ ¬(bundleDir d j≤bundleDir d n ∧ bundleDir d n<bundleDir d k)))

private instance decWindows (d : Fin 4→Fin 6) (n m j k : Fin 4) : Decidable (windows d n m j k) := by
  unfold windows;infer_instance

private def otherPair (d : Fin 4→Fin 6) (col : Bool) (n m j k : Fin 4) : Prop :=
  Clock.parityColor col j≠Clock.parityColor col n ∧ Clock.parityColor col k≠Clock.parityColor col n ∧
  windows d n m j k
private instance decOtherPair (d : Fin 4→Fin 6) (col : Bool) (n m j k : Fin 4) :
    Decidable (otherPair d col n m j k) := by unfold otherPair;infer_instance
private def findPair (d : Fin 4→Fin 6) (col : Bool) (n m : Fin 4) : Prop :=
  n≠m → Clock.parityColor col n=Clock.parityColor col m → ∃j k : Fin 4,otherPair d col n m j k
private instance decFindPair (d : Fin 4→Fin 6) (col : Bool) (n m : Fin 4) :
    Decidable (findPair d col n m) := by unfold findPair;infer_instance
private def allPairs (d : Fin 4→Fin 6) (col : Bool) : Prop := ∀n m : Fin 4,findPair d col n m
private instance decAllPairs (d : Fin 4→Fin 6) (col : Bool) : Decidable (allPairs d col) := by
  unfold allPairs;infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
private theorem choose_complement : ∀a b c d : Fin 6,a<b→b<c→c<d→
    allPairs ![a,b,c,d] false ∧ allPairs ![a,b,c,d] true := by decide

theorem found (d : Fin 4→Fin 6) (ord : StrictMono d) {col : Bool} {n m : Fin 4}
    (ne : n≠m) (same : Clock.parityColor col n=Clock.parityColor col m) :
    ∃j k : Fin 4,Clock.parityColor col j≠Clock.parityColor col n ∧ Clock.parityColor col k≠Clock.parityColor col n ∧
      windows d n m j k := by
  have eq : ![d 0,d 1,d 2,d 3]=d := by funext l;fin_cases l <;> simp
  have H :=choose_complement (d 0) (d 1) (d 2) (d 3) (ord (by decide)) (ord (by decide)) (ord (by decide))
  rw [eq] at H
  cases col
  · exact H.1 n m ne same
  · exact H.2 n m ne same

#print axioms found
end KiwiLean.R404.Triangular.GPSLocal

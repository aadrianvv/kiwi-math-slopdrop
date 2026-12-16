import KiwiLean.R398.KSHexPairs
import KiwiLean.R398.KSHexTrace
import KiwiLean.R398.KSHexPlanar

/-! # The three literal Cardy boundary side lines
The only drawing premises of the exact four-disorder calculation are
now supplied by the actual equilateral honeycomb and the conformal
boundary parameter. No boundary identity is assumed here. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set Real Cardy Boundary KiwiLean.R404.Triangular
open scoped Classical
noncomputable section

theorem actual_traceSeparated {V : Set Site} (D : Pointed V) :
    TraceSeparated (fun x : Vertex V => D.relative (actual x)) :=
  fun p q off => trace_disjoint D off p q (fun _ h => h) (fun _ h => h)

theorem boundaryPairs_actual : SC.BoundaryPairs := by
  intro V _ dom D z A pos w i t mid arc
  obtain ⟨m,h,p⟩ := pos.arc_mid w mid arc
  have location (j : Fin 3) : D.relative (actual (A.vertex j)) = direction (![0,z 0,z 1] j) := by
    rw [Anchors.vertex,actual_middle,pos j,D.relative_edge]
    rfl
  have pointLocation : D.relative (actual (middleVertex h.1))=direction t := by
    rw [actual_middle,p,D.relative_edge]
  rw [← p]
  exact side_of_trace dom A (actual_traceSeparated D) h w arc location pointLocation

theorem fourth_forbidden_actual {V : Set Site} [Finite V] {D : Pointed V} {z : Triple}
    {A : Anchors V} (pos : A.Positioned D z) (w : SC.Wide z) {m : Mid} (h : A.Good m)
    (p : point m=D.edge (z 2))
    (ξ : LoopFibre (graph V) (namedMarks A.vertex (middleVertex h.1))) :
    (A.geometry h).label ξ ≠ 1 := by
  apply fourth_forbidden_of_trace A (actual_traceSeparated D) h w _ _ ξ
  · intro j
    rw [Anchors.vertex,actual_middle,pos j,D.relative_edge]
    rfl
  · rw [actual_middle,p,D.relative_edge]

#print axioms boundaryPairs_actual
#print axioms fourth_forbidden_actual

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

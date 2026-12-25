import KiwiLean.R404.TriangularContourBoxes
import KiwiLean.R404.TriangularReservoirScale
import KiwiLean.R398.ArmDomain
/-! # A genuine jagged board cannot trap an outside site inside one of its cycles
Uses the literal no-hole, arbitrarily-far complementary-walk axiom of a lattice
domain. Thus a walk to an exposed tile is enough to force a site intersection
with a surrounding cycle; no comparison of prime ends is hidden here. -/
noncomputable section
namespace KiwiLean.R398.Arm
open Set KiwiLean.R404.Triangular
theorem true_domain_cycle_fills {V:Set Site} (dom:Domain V) {C:LatticeCycle} {x:Site}
  (inV:C.vertices⊆V) (sur:C.Surrounds x) : C.inside x ⊆ V :=by
  obtain ⟨r,bound⟩:=sur.2
  obtain ⟨K,upper⟩:=((finite_boxAround x r).image euclideanRadius).bddAbove
  intro y yin
  by_contra out
  obtain ⟨z,w,far⟩:=dom.2.2.2 y out K
  have off : Disjoint Vᶜ C.vertices:=disjoint_left.mpr fun _ ext cv=>ext (inV cv)
  exact (not_lt_of_ge (upper (mem_image_of_mem _ (bound (C.inside_of_walk_disjoint_vertices yin w off))))) far
theorem true_wall_path_hits_cycle {V U:Set Site} (dom:Domain V) {C:LatticeCycle} {x a p y:Site}
    (inV:C.vertices⊆V) (sur:C.Surrounds x) (ain:a∈C.inside x) (w:Walk U a p)
    (adj:adjacent p y) (out:y∉V):(C.vertices∩U).Nonempty:=by
  by_contra hn
  have off:Disjoint U C.vertices:=disjoint_left.mpr fun i hi cv=>hn ⟨i,cv,hi⟩
  have pin:=C.inside_of_walk_disjoint_vertices ain w off
  have ext:y∉C.inside x:=fun h=>out (true_domain_cycle_fills dom inV sur h)
  exact out (inV (C.adjacent_leave_inside pin adj ext))
#print axioms true_domain_cycle_fills
#print axioms true_wall_path_hits_cycle
end KiwiLean.R398.Arm

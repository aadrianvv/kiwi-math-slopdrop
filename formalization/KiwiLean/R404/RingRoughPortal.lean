import KiwiLean.R404.RingRoughRouteSnapshot

/-! A sector test with an arbitrary outer domain. For a face test
we stop on the inside of a departing edge. For a second-row test
we use the entire domain, so that shrinking the domain also weakens
the exclusions. Both comparisons go in the same direction. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Clock Corridor Seam.Arms Nolin Nolin.Gates RimRead
open scoped Classical

variable {l r h s : ℕ} {U V : ℝ} {D : Set Site} {u : Config}

def port (D : Set Site) (r : ℕ) (u : Config) (b : Bool) (a : Fin (8*l)) (T : Set Site) :=
  across {x | x ∈ D ∧ x ∉ boxAround 0 (l*r-1) ∧ u x = b} (sector r a) T

def portEdge (D : Set Site) := {x | ∃ y, adjacent x y ∧ y ∉ D}

theorem port_mono {E : Set Site} (sub : D ⊆ E) {b : Bool} {a : Fin (8*l)} {T : Set Site}
    (path : port D r u b a T) : port E r u b a T := by
  obtain ⟨x,hx,y,hy,w⟩ := path
  refine ⟨x,hx,y,hy,w.mono ?_⟩; exact fun _ hz => ⟨sub hz.1,hz.2⟩

theorem port_lower (scale : RoadScale l r h s V) (lo : inside V ⊆ D) (hi : D ⊆ inside (U-1))
    {b : Bool} {a : Fin (8*l)} (path : road U r u b a (diskExit (U-1))) :
    port D r u b a (portEdge D) := by
  obtain ⟨x,hx,y,hy,w⟩ := path
  have xd : x ∈ D := lo (scale.room (by have := hx.1; change latticeDist 0 x ≤ _;omega))
  rcases w.stay_or_first_exit xd with stay | ⟨z,t,p,e,_,out⟩
  · exact False.elim ((not_lt.mpr (show U-1 ≤ euclideanRadius y from hy)) (hi stay.target_mem.2))
  refine ⟨x,hx,z,⟨t,e,out⟩,p.mono ?_⟩; exact fun _ hz => ⟨hz.2,hz.1.2⟩

theorem port_upper (scale : RoadScale l r h s V) (lo : inside V ⊆ D)
    {b : Bool} {a : Fin (8*l)} (path : port D r u b a (portEdge D)) :
    road V r u b a (diskExit (V-1)) := by
  obtain ⟨x,hx,y,⟨q,edge,out⟩,w⟩ := path
  have xd : x ∈ inside V := scale.room (by have := hx.1; change latticeDist 0 x ≤ _;omega)
  have last {p q : Site} (adj : adjacent p q) (out : q ∉ inside V) : p ∈ diskExit (V-1) := by
    have low : V ≤ euclideanRadius q := le_of_not_gt out
    change V-1 ≤ euclideanRadius p
    linarith only [low,adjacent_euclideanRadius_le adj]
  rcases w.stay_or_first_exit xd with stay | ⟨z,t,p,e,_,exit⟩
  · refine ⟨x,hx,y,last edge (fun h => out (lo h)),stay.mono ?_⟩; exact fun _ hz => ⟨hz.2,hz.1.2⟩
  refine ⟨x,hx,z,last e exit,p.mono ?_⟩; exact fun _ hz => ⟨hz.2,hz.1.2⟩

#print axioms port_lower
#print axioms port_upper
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim

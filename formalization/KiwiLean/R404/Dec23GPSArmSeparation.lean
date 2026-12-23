import KiwiLean.R404.Dec23GPSClockLandingOrder
import KiwiLean.R404.Dec23GPSClockOppositeOrder
import KiwiLean.R404.Dec23GPSExteriorStarWinding

/-! The two same-color rays of alternating single-hex arms are in distinct
monochromatic clusters of the entire punctured box. Two opposing rays reach
its boundary and so have access to the actual exterior face. A connecting
path for the same-color pair would form a two-spoke closed walk whose integer
winding separates these two exterior sectors. No continuum Jordan axiom. -/
noncomputable section
open Real Set Function
open scoped BigOperators
namespace KiwiLean.R404.Triangular.GPSLocal
open PlaneCell

theorem opposite_clusters {w : Config} {t : ℕ} (A : Clock.Threads w {z | latticeDist 0 z=t})
    {n m : Fin 4} (nm : n≠m) (same : Clock.parityColor A.first n=Clock.parityColor A.first m) :
    ¬Walk {u | u∈boxAround 0 t ∧ u≠0 ∧ w u=Clock.parityColor A.first n}
      (Clock.neighbor (A.direction n)) (Clock.neighbor (A.direction m)) := by
  intro walk
  let V := insert (0:Site) {u | u∈boxAround 0 t ∧ w u=Clock.parityColor A.first n}
  have room : V⊆boxAround 0 t := by
    rintro u (hub|⟨h,_⟩)
    · rw [hub];simp [boxAround,latticeDist_self]
    · exact h
  have coord (l : Fin 4) : Clock.neighbor (A.direction l)=starRay 0 (bundleDir A.direction l) := by
    have H := clock_to_star 0 (bundleDir A.direction l)
    rw [zero_add,show bundleDir A.direction l+1=A.direction l by unfold bundleDir;omega] at H
    exact H
  have trip (j : Fin 4) (other : Clock.parityColor A.first j≠Clock.parityColor A.first n) :
      exteriorCell V 0 t (star 0 (bundleDir A.direction j)) := by
    obtain ⟨y,far,path⟩:=A.reaches j
    apply exit_ray_exterior room far
    rw [←coord]
    refine Walk.mono (V:=Vᶜ) ?_ path
    intro u hu
    change u∉V
    intro hV
    obtain ⟨neq,col⟩:=A.colored j u hu
    rcases hV with e|⟨_,e⟩
    · exact neq e
    · exact other (col.symm.trans e)
  have base : (0:Site)∈V := mem_insert _ _
  have P : Walk (V \ {0}) (starRay 0 (bundleDir A.direction n)) (starRay 0 (bundleDir A.direction m)) := by
    rw [←coord,←coord]
    refine Walk.mono (V:=V \ {0}) ?_ walk
    intro z h
    exact ⟨Or.inr ⟨h.1,h.2.2⟩,h.2.1⟩
  obtain ⟨j,k,cj,ck,order,cases⟩:=found A.direction A.ordered nm same
  rcases cases with H|H
  · exact exterior_no_path base order (trip _ cj) (trip _ ck) H.1 H.2 P
  · exact exterior_no_path base order (trip _ cj) (trip _ ck) H.1 H.2 P.symm
#print axioms opposite_clusters
end KiwiLean.R404.Triangular.GPSLocal

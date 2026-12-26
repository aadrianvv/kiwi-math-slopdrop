import KiwiLean.R404.Dec26RankedRoadActualFloor

/-! Reflection in the diagonal and reversal of both colours preserve
the actual original annular experiment, not just its RSW certificate.
The first colour is free and the missing pairing is a graph predicate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set MeasureTheory Clock KiwiLean.R398 KiwiLean.R398.Arm
open scoped Classical

def mirrorSite (x:Site):Site:=(x.2,x.1)
def dualMirror (u:Config):Config:=fun x=>!u (mirrorSite x)
theorem mirror_twice (x:Site):mirrorSite (mirrorSite x)=x:=rfl
theorem mirror_euclidean (x:Site):euclideanRadius (mirrorSite x)=euclideanRadius x:=
  radius_turned_ray 2 x
theorem mirror_lattice (x:Site):latticeDist 0 (mirrorSite x)=latticeDist 0 x:=by
  simp only [latticeDist,sub_zero]
  exact siteRadius_orientSite true false x
theorem mirror_walk {D:Set Site}{x y:Site}(h:Walk D x y):
    Walk (mirrorSite ⁻¹' D) (mirrorSite x) (mirrorSite y):=
  h.orient_of_mapsTo true false (fun _ m=>m)
theorem mirror_connector {D:Set Site}{a c b d:Site}(h:connectors D a c b d):
    connectors (mirrorSite ⁻¹' D) (mirrorSite a) (mirrorSite c) (mirrorSite b) (mirrorSite d):=by
  obtain ⟨U,V,ru,rv,off,uv,wx⟩:=h
  exact ⟨mirrorSite ⁻¹' U,mirrorSite ⁻¹' V,fun _ m=>ru m,fun _ m=>rv m,
    disjoint_left.mpr (fun _ x y=>disjoint_left.mp off x y),mirror_walk uv,mirror_walk wx⟩
theorem mirror_disk (R:ℝ):mirrorSite ⁻¹' {x|euclideanRadius x<R}={x|euclideanRadius x<R}:=by
  ext x
  change (euclideanRadius (mirrorSite x)<R) ↔ euclideanRadius x<R
  rw [mirror_euclidean]
theorem dualMirror_twice (u:Config):dualMirror (dualMirror u)=u:=by
  funext x;simp [dualMirror,mirror_twice]
theorem dualMirror_preserves:MeasurePreserving dualMirror (siteLaw critical) (siteLaw critical):=
  (show MeasurePreserving flipColors (siteLaw critical) (siteLaw critical) from ⟨measurable_flipColors,criticalLaw_map_flip⟩).comp
    (measurePreserving_orientConfig true false critical)

theorem ActualDiskRoutes.dual {R:ℝ}{s:ℕ}{u:Config}(A:ActualDiskRoutes R s u):
    Nonempty (ActualDiskRoutes R s (dualMirror u)):=by
  have neg(i:Fin 4):(!parityColor A.first i)=parityColor (!A.first) i:=by
    simp only [parityColor]
    split <;> rfl
  refine ⟨⟨!A.first,fun i=>mirrorSite (A.start i),fun i=>mirrorSite (A.last i),
    fun i=>mirrorSite (A.exit i),fun i=>mirrorSite ⁻¹' A.trace i,fun i=>(mirror_lattice _).trans (A.rim i),
    fun i=>mirror_walk (A.path i),?_,?_,?_,fun i=>adjacent_orientSite (A.edge i) true false,
    fun i=>(A.far i).trans_eq (mirror_euclidean _).symm,?_,?_,?_⟩⟩
  · intro i j no
    exact disjoint_left.mpr fun _ x y=>disjoint_left.mp (A.off no) x y
  · intro i z inc
    have old:=A.sub i inc
    refine ⟨lt_of_eq_of_lt (mirror_euclidean z).symm old.1,?_⟩
    exact fun h=>old.2 (show latticeDist 0 (mirrorSite z)≤s from (mirror_lattice z).le.trans h)
  · intro i z inc
    exact (congrArg Bool.not (A.color i _ inc)).trans (neg i)
  · intro i
    change (!u (mirrorSite (mirrorSite (A.exit i))))=_
    rw [mirror_twice,A.lastColor,neg]
  · intro i j h
    exact A.distinct (congrArg mirrorSite h)
  intro h
  have H:=mirror_connector h
  rw [mirror_disk] at H
  exact A.cyclic H

theorem genuine_ring_mirrored {A:Finset Site}(symmetric:∀i∈A,mirrorSite i∈A)(R:ℝ)(s:ℕ):
    dualMirror ⁻¹' genuineDiskRings R s A=genuineDiskRings R s A:=by
  have go(u:Config)(yes:u∈genuineDiskRings R s A):dualMirror u∈genuineDiskRings R s A:=by
    intro i hi
    obtain ⟨r⟩:=yes (mirrorSite i) (symmetric i hi)
    exact r.dual
  ext u
  exact ⟨fun h=>dualMirror_twice u ▸ go _ h,go u⟩

#print axioms genuine_ring_mirrored
#print axioms dualMirror_preserves
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end

import KiwiLean.R404.Dec26IntegerRoomQueries
import KiwiLean.R404.Dec26RankedRoadExteriorRays

/-! The four alternating-colour roads can be observed as a *fixed*
panel of ordinary sharp-terminal queries on every integer mesh. No
colour recoupling is used. Each of the four boards is an actual
rotation of [2,32] × [-1,1], and the banks are its two end faces. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Clock Arms RimRead
open scoped Classical

def roadBoard (i:Fin 4)(D:Rect):Rect:=
 ![⟨-D.yhi,-D.ylo,-D.xhi,-D.xlo⟩,D,⟨D.ylo,D.yhi,D.xlo,D.xhi⟩,⟨-D.xhi,-D.xlo,-D.yhi,-D.ylo⟩] i

theorem mem_roadBoard (i:Fin 4)(D:Rect)(z:Site):
    z∈(roadBoard i D).sites ↔ turnRay i z∈D.sites:=by
  fin_cases i <;> simp [Rect.sites,roadBoard,turnRay,raySwap,rayNeg,orientSite] <;> omega

theorem room_roadBoard (i:Fin 4)(D:Rect)(n:ℕ):
    room (roadBoard i D) n=roadBoard i (room D n):=by
  fin_cases i <;> simp [room,roadBoard]

def roadQuery (i:Fin 4):Query where
  domain := roadBoard i ⟨2,32,-1,1⟩
  left := roadBoard i ⟨2,2,-1,1⟩
  right := roadBoard i ⟨32,32,-1,1⟩
  colour := parityColor true i
  proper := by fin_cases i <;> decide
  left_inside := by fin_cases i <;> norm_num [Rect.inside,roadBoard]
  right_inside := by fin_cases i <;> norm_num [Rect.inside,roadBoard]
  left_active := by fin_cases i <;> decide
  right_active := by fin_cases i <;> decide
  apart := by
    refine disjoint_left.mpr fun ⦃z⦄ hl hr=>?_
    obtain ⟨l,r,_,_⟩:= (mem_roadBoard i _ z).mp hl
    obtain ⟨l',r',_,_⟩:=(mem_roadBoard i _ z).mp hr
    change 2≤(turnRay i z).1 at l
    change (turnRay i z).1≤2 at r
    change 32≤(turnRay i z).1 at l'
    omega

private theorem fixed_face (i:Fin 4)(n:ℕ)(v:Site):
    v∈(room (roadQuery i).domain n).sites ↔ turnRay i v∈baseRoad (2*(n+1)) (30*(n+1)) (n+1):=by
  change v∈(room (roadBoard i _) n).sites ↔ _
  rw [room_roadBoard,mem_roadBoard]
  change ((2:ℤ)*_ ≤ _ ∧ _ ≤ 32*_ ∧ (-1:ℤ)*_ ≤ _ ∧ _ ≤ (1:ℤ)*_)
    ↔ (_≤_ ∧ _≤_) ∧ (_≤_ ∧ _≤_)
  push_cast
  omega

private theorem fixed_ports (i:Fin 4)(n:ℕ)(v:Site):
    (v∈(room (roadQuery i).left n).sites ↔ (turnRay i v).1=2*((n+1:ℕ):ℤ) ∧ v∈(room (roadQuery i).domain n).sites) ∧
    (v∈(room (roadQuery i).right n).sites ↔ (turnRay i v).1=32*((n+1:ℕ):ℤ) ∧ v∈(room (roadQuery i).domain n).sites):=by
  change (_∈(room (roadBoard i _) _).sites ↔ _ ∧ _∈(room (roadBoard i _) _).sites) ∧
         (_∈(room (roadBoard i _) _).sites ↔ _ ∧ _∈(room (roadBoard i _) _).sites)
  simp only [room_roadBoard,mem_roadBoard]
  simp only [Rect.sites,Set.mem_ofPred_eq,room]
  push_cast
  omega

private theorem literal_color (i:Fin 4)(u:Config)(v:Site):
    v∈openSites (readRoad i u) ↔ u (turnRay i v)=parityColor true i:=by
  change (if parityColor true i then u (turnRay i v) else !(u (turnRay i v)))=true ↔ _
  cases parityColor true i <;> simp

theorem road_query_hit (i:Fin 4)(n:ℕ):
    (roadQuery i).hit n=rayEvent (2*(n+1)) (30*(n+1)) (n+1) i:=by
  ext u
  let D:=(room (roadQuery i).domain n).sites
  let sites:=openSites (readRoad i u)∩baseRoad (2*(n+1)) (30*(n+1)) (n+1)
  have change_sites (v:Site): v∈D∩{z|u z=parityColor true i} ↔ turnRay i v∈sites:=by
    simp only [D,sites,mem_inter_iff,mem_ofPred_eq,fixed_face,literal_color,turnRay_twice,and_comm]
  constructor
  · rintro ⟨l,hl,r,hr,w⟩
    obtain ⟨left,_⟩:=(fixed_ports i n l).1.mp hl
    obtain ⟨right,_⟩:=(fixed_ports i n r).2.mp hr
    refine ⟨turnRay i l,turnRay i r,by exact_mod_cast left,?_,?_⟩
    · push_cast
      omega
    exact w.orient_of_mapsTo (raySwap i) (rayNeg i) fun v h=>(change_sites v).mp h
  rintro ⟨l,r,left,right,p⟩
  have inv(v:Site)(inc:v∈sites):turnRay i v∈D∩{z|u z=parityColor true i}:=by
    apply (change_sites _).mpr
    simpa only [turnRay_twice] using inc
  have path:=p.orient_of_mapsTo (raySwap i) (rayNeg i) inv
  refine ⟨turnRay i l,(fixed_ports i n _).1.mpr ⟨?_,path.1.1⟩,turnRay i r,
    (fixed_ports i n _).2.mpr ⟨?_,path.target_mem.1⟩,path⟩
  · rw [turnRay_twice]
    exact_mod_cast left
  rw [turnRay_twice]
  push_cast at right ⊢
  omega

#print axioms road_query_hit
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end

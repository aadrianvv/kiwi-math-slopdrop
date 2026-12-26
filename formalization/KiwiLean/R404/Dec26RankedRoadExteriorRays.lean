import KiwiLean.R404.Dec25CorridorFourRoads
import KiwiLean.R404.TriangularContourBoxes
import KiwiLean.R404.TriangularEuclideanDisk

/-! A disk exit lying in one of the four physical RSW roads admits a
straight continuation, in its original road and completely OUTSIDE
the open Euclidean disk, all the way to the corresponding face of
the common outer square. No conformal chart is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Clock KiwiLean.R398.Arm
open scoped Classical

theorem turnRay_twice (i:Fin 4)(z:Site):turnRay i (turnRay i z)=z:=
  orientSite_involutive _ _ _

theorem radius_turned_ray (i:Fin 4)(z:Site):euclideanRadius (turnRay i z)=euclideanRadius z:=by
  apply (sq_eq_sq₀ (show 0≤euclideanRadius _ from norm_nonneg _)
      (show 0≤euclideanRadius _ from norm_nonneg _)).mp
  fin_cases i <;> simp [euclideanRadius_sq,turnRay,raySwap,rayNeg,orientSite] <;> ring

theorem euclidean_east_monotone {x u y:ℤ}(pos:0≤x)(near:-x≤y)(hi:x≤u):
    euclideanRadius (x,y)≤euclideanRadius (u,y):=by
  apply (sq_le_sq₀ (show 0≤euclideanRadius _ from norm_nonneg _)
      (show 0≤euclideanRadius _ from norm_nonneg _)).mp
  rw [euclideanRadius_sq,euclideanRadius_sq]
  change (x:ℝ)^2+x*y+(y:ℝ)^2≤(u:ℝ)^2+u*y+(y:ℝ)^2
  have lu:(0:ℝ)≤(u:ℝ)-x:=sub_nonneg.mpr (by exact_mod_cast hi)
  have pl:(0:ℝ)≤(u:ℝ)+x+y:=by exact_mod_cast (show (0:ℤ)≤u+x+y by omega)
  nlinarith only [mul_nonneg lu pl]

def outsideRoad (R:ℝ)(a t h:ℕ)(i:Fin 4):Set Site:=
  rayRoad a t h i ∩ {z|R≤euclideanRadius z}
def roadTip (a t:ℕ)(i:Fin 4)(z:Site):Site:=
  turnRay i ((a:ℤ)+t,(turnRay i z).2)

theorem outer_road_walk {a t h:ℕ}{R:ℝ}(room:h≤a)(i:Fin 4){z:Site}
    (inside:z∈rayRoad a t h i)(exit:R≤euclideanRadius z):
    Walk (outsideRoad R a t h i) z (roadTip a t i z):=by
  let v:=turnRay i z
  have mem:v∈baseRoad a t h:=inside
  obtain ⟨lx,ux,ly,uy⟩:=base_membership mem
  have P:=walk_integer_row (l:=v.1) (u:=(a:ℤ)+t) (b:=v.2) (T:={v.2})
      (Set.mem_singleton v.2) (a:=v.1) ⟨le_rfl,ux⟩ (c:=(a:ℤ)+t) ⟨ux,le_rfl⟩
  have go:MapsTo (turnRay i) (Icc v.1 ((a:ℤ)+t) ×ˢ ({v.2}:Set ℤ)) (outsideRoad R a t h i):=by
    rintro ⟨x,y⟩ ⟨⟨lb,ub⟩,eqn⟩
    change y=v.2 at eqn
    subst y
    change turnRay i (turnRay i (x,v.2))∈baseRoad a t h ∧ R≤euclideanRadius (turnRay i (x,v.2))
    rw [turnRay_twice,radius_turned_ray]
    refine ⟨⟨⟨lx.trans lb,ub⟩,ly,?_⟩,?_⟩
    · change v.2≤ -(h:ℤ)+((2*h:ℕ):ℤ);omega
    have rr:euclideanRadius v=euclideanRadius z:=radius_turned_ray i z
    have positive:(0:ℤ)≤v.1:=by omega
    have taper:-v.1≤v.2:=by omega
    calc R≤euclideanRadius v:=rr.symm ▸ exit
         _≤euclideanRadius (x,v.2):=euclidean_east_monotone (x:=v.1) (u:=x) (y:=v.2) positive taper lb
  have fin:=P.orient_of_mapsTo (raySwap i) (rayNeg i) go
  change Walk _ (turnRay i v) (roadTip a t i z) at fin
  simpa only [v,turnRay_twice] using fin

theorem roadTips_on_four_faces (a t:ℕ)(z:Fin 4→Site):
    (roadTip a t 3 (z 3)).1= -((a:ℤ)+t) ∧ (roadTip a t 1 (z 1)).1=(a:ℤ)+t ∧
    (roadTip a t 0 (z 0)).2= -((a:ℤ)+t) ∧ (roadTip a t 2 (z 2)).2=(a:ℤ)+t:=by
  simp [roadTip,turnRay,raySwap,rayNeg,orientSite]

#print axioms outer_road_walk
#print axioms roadTips_on_four_faces
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end

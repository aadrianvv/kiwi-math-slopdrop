import KiwiLean.R404.Dec25CorridorArmLastHits
import KiwiLean.R398.Dec23RectangleCylinders
import KiwiLean.R398.Dec23CriticalColorReversal

/-! Four independent literal radial roads. Each is a true rotated/reflected
horizontal lattice rectangle: the only transformations used are exchange of
the two axial coordinates and simultaneous negation, both graph symmetries.
The order below is the exact Nolin bottom/right/top/left order. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set MeasureTheory Clock KiwiLean.R398 KiwiLean.R398.Arm
open scoped Classical ENNReal

def raySwap (i:Fin 4):Bool:=![true,false,true,false] i
def rayNeg (i:Fin 4):Bool:=![true,false,false,true] i
def turnRay (i:Fin 4):Site→Site:=orientSite (raySwap i) (rayNeg i)
def baseRoad (a t h:ℕ):Set Site:=axisRectangle a (-(h:ℤ)) t (2*h)
def rayRoad (a t h:ℕ)(i:Fin 4):Set Site:=turnRay i ⁻¹' baseRoad a t h
def readRoad (i:Fin 4)(u:Config):Config:=fun z=>if parityColor true i then u (turnRay i z) else !(u (turnRay i z))
def rayEvent (a t h:ℕ)(i:Fin 4):Set Config:=(readRoad i) ⁻¹' horizontalRect a (-(h:ℤ)) t (2*h)

theorem base_membership {a t h:ℕ}{z:Site}(mem:z∈baseRoad a t h):
    (a:ℤ)≤z.1 ∧ z.1≤(a:ℤ)+t ∧ -(h:ℤ)≤z.2 ∧ z.2≤h:=by
  obtain ⟨⟨p,q⟩,l,r⟩:=mem
  change z.2≤ -(h:ℤ)+((2*h:ℕ):ℤ) at r
  exact ⟨p,q,l,by omega⟩

theorem ray_bounds {a t h:ℕ}(ht:h≤a)(i:Fin 4)(z:Site)(mem:z∈rayRoad a t h i):
    z∈boxAround 0 (a+t):=by
  obtain ⟨p,q,l,r⟩:=base_membership mem
  change siteRadius (z-0)≤a+t
  rw [sub_zero,←siteRadius_orientSite (raySwap i) (rayNeg i) z]
  change max (turnRay i z).1.natAbs (turnRay i z).2.natAbs≤a+t
  omega

theorem roads_apart {a h:ℕ}(gap:h<a)(t:ℕ):
    Pairwise fun i j=>Disjoint (rayRoad a t h i) (rayRoad a t h j):=by
  intro i j ne
  apply disjoint_left.mpr
  intro z p q
  obtain ⟨pi,_,li,ri⟩:=base_membership p
  obtain ⟨pj,_,lj,rj⟩:=base_membership q
  fin_cases i <;> fin_cases j <;> simp_all [turnRay,raySwap,rayNeg,orientSite] <;> omega

theorem road_price (a t h:ℕ)(i:Fin 4):
    (siteLaw critical).real (rayEvent a t h i)=
      (siteLaw critical).real (horizontalRect a (-(h:ℤ)) t (2*h)):=by
  have P:MeasurePreserving (readRoad i) (siteLaw critical) (siteLaw critical):=by
    cases C:parityColor true i
    · have R:MeasurePreserving flipColors (siteLaw critical) (siteLaw critical):=⟨measurable_flipColors,criticalLaw_map_flip⟩
      have eqn : readRoad i = flipColors ∘ orientConfig (raySwap i) (rayNeg i) := by
        funext u z; simp [readRoad,C,flipColors,orientConfig,turnRay]
      rw [eqn]
      exact R.comp (measurePreserving_orientConfig (raySwap i) (rayNeg i) critical)
    · have eqn : readRoad i = orientConfig (raySwap i) (rayNeg i) := by
        funext u z; simp [readRoad,C,orientConfig,turnRay]
      rw [eqn]
      exact measurePreserving_orientConfig (raySwap i) (rayNeg i) critical
  exact P.measureReal_preimage ((local_horizontalRect ..).measurableSet (axisRectangle_finite ..)).nullMeasurableSet

theorem road_local (a t h:ℕ)(i:Fin 4): ReadsColors (rayRoad a t h i) (rayEvent a t h i):=by
  intro u v eq
  apply local_horizontalRect
  intro z mem
  have h:(turnRay i z)∈rayRoad a t h i:=by
    change orientSite (raySwap i) (rayNeg i) (orientSite (raySwap i) (rayNeg i) z)∈baseRoad a t h
    rwa [orientSite_involutive]
  simp only [readRoad,eq h]

theorem four_roads_probability {a h:ℕ}(wide:h<a)(t:ℕ):
    (siteLaw critical).real (⋂i:Fin 4,rayEvent a t h i)=
      ((siteLaw critical).real (horizontalRect a (-(h:ℤ)) t (2*h)))^4:=by
  rw [siteLaw_iInter_eq_prod_of_disjoint_support critical (rayRoad a t h) (roads_apart wide t)
    (fun i=>(finite_boxAround 0 (a+t)).subset (ray_bounds wide.le i)) (rayEvent a t h) (road_local a t h)]
  simp only [road_price,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

#print axioms roads_apart
#print axioms four_roads_probability
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end


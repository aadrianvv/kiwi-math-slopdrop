import KiwiLean.R404.Dec26RankedRoadNoPair
import KiwiLean.R404.Dec25CorridorArmLastHits
import KiwiLean.R404.TriangularPivotalScales

/-! Literal certificate for the unpainted ranked ring, including actual
first-exit neighbours, all four unmodified colours, and the forbidden
pairing. The last-square-hit trimming is the elementary one from
Dec25CorridorFreeRoadArms; unlike a free-hole test the conclusion keeps
the first outside exits and does not repaint any site. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Clock KiwiLean.R398.Arm
open scoped Classical

structure ActualDiskRoutes (R:ℝ)(s:ℕ)(u:Config) where
  first:Bool
  start:Fin 4→Site
  last:Fin 4→Site
  exit:Fin 4→Site
  trace:Fin 4→Set Site
  rim:∀i,latticeDist 0 (start i)=s+1
  path:∀i,Walk (trace i) (start i) (last i)
  off:Pairwise fun i j=>Disjoint (trace i) (trace j)
  sub:∀i,trace i⊆{z|euclideanRadius z<R}\boxAround 0 s
  color:∀i z,z∈trace i→u z=parityColor first i
  edge:∀i,adjacent (last i) (exit i)
  far:∀i,R≤euclideanRadius (exit i)
  lastColor:∀i,u (exit i)=parityColor first i
  distinct:Function.Injective exit
  cyclic:¬connectors {z|euclideanRadius z<R} (last 0) (last 2) (last 1) (last 3)

private def roadSites (u:Config)(a t h s:ℕ)(i:Fin 4):Set Site:=
  rayRoad a t h i ∩ {v|v∉boxAround 0 s ∧ u v=parityColor true i}

private theorem first_exit_on_road {a h t s:ℕ}{R:ℝ}(small:h<a)(start:a≤s)(far:s+1<a+t)
    (target:2*R≤(a:ℝ)+t)(near:2*((s:ℝ)+2)<R)(i:Fin 4)(u:Config)(cross:u∈rayEvent a t h i):
    ∃ x l z:Site,latticeDist 0 x=s+1 ∧ Walk (roadSites u a t h s i∩{v|euclideanRadius v<R}) x l ∧
        adjacent l z ∧ z∈roadSites u a t h s i ∧ R≤euclideanRadius z:=by
  obtain ⟨l,r,left,right,p⟩:=cross
  obtain ⟨_,_,lb,ub⟩:=base_membership p.1.2
  have low:latticeDist 0 l≤s+1:=by simp only [latticeDist,sub_zero,siteRadius];omega
  have big:s+1<latticeDist 0 r:=by simp only [latticeDist,sub_zero,siteRadius];omega
  obtain ⟨x,rx,W⟩:=last_square_contact p low big
  have turn(v:Site):latticeDist 0 (turnRay i v)=latticeDist 0 v:=by
    simp only [latticeDist,sub_zero,turnRay,siteRadius_orientSite]
  have rim: latticeDist 0 (turnRay i x)=s+1:=(turn x).trans rx
  have outer:R≤euclideanRadius (turnRay i r):=by
    have d:((a+t:ℕ):ℝ)≤siteRadius (turnRay i r):=by
      rw [turnRay,siteRadius_orientSite]
      exact_mod_cast (show a+t≤siteRadius r by simp only [siteRadius];omega)
    push_cast at d
    linarith only [target,d,latticeRadius_le_twice_euclidean (turnRay i r)]
  have inward:euclideanRadius (turnRay i x)<R:=by
    have f:=euclideanRadius_le_two_latticeDist_zero (turnRay i x)
    rw [rim] at f
    push_cast at f
    linarith
  have colored:Walk (roadSites u a t h s i) (turnRay i x) (turnRay i r):=by
    apply W.orient_of_mapsTo (raySwap i) (rayNeg i)
    intro v hv
    obtain ⟨⟨cv,box⟩,out⟩:=hv
    change turnRay i (turnRay i v)∈baseRoad a t h ∧ turnRay i v∉boxAround 0 s ∧ u (turnRay i v)=_
    refine ⟨(turnRay_twice i v).symm ▸ box,?_,?_⟩
    · change ¬latticeDist 0 (turnRay i v)≤s
      rw [turn]
      rcases out with eq|no
      · rw [eq,rx];omega
      exact fun q=>no (show v∈boxAround 0 (s+1) from q.trans (Nat.le_succ s))
    · change readRoad i u v=true at cv
      cases h:parityColor true i <;> simpa [readRoad,h] using cv
  rcases colored.stay_or_first_exit (show turnRay i x∈{z|euclideanRadius z<R} from inward) with all|⟨v,z,path,step,old,out⟩
  · exact (outer.not_gt all.target_mem.2).elim
  exact ⟨_,_,_,rim,path,step,old,le_of_not_gt out⟩

theorem four_roads_original_ring {a h t s:ℕ}{R:ℝ}(small:h<a)(start:a≤s)(far:s+1<a+t)
    (target:2*R≤(a:ℝ)+t)(near:2*((s:ℝ)+2)<R):
    (⋂i:Fin 4,rayEvent a t h i) ⊆ {u|Nonempty (ActualDiskRoutes R s u)}:=by
  intro u ok
  choose x l z rim path edge hit outer using fun i=>first_exit_on_road small start far target near i u (mem_iInter.mp ok i)
  let T i:=roadSites u a t h s i∩{v|euclideanRadius v<R}
  have sub i:T i⊆rayRoad a t h i:=fun _ hv=>hv.1.1
  have support i:z i∈rayRoad a t h i:=(hit i).1
  refine ⟨⟨true,x,l,z,T,rim,path,fun i j ne=>(roads_apart small t ne).mono (sub i) (sub j),
    fun _ _ h=>⟨h.2,h.1.2.1⟩,fun _ _ h=>h.1.2.2,edge,outer,fun i=>(hit i).2.2,?_,?_⟩⟩
  · intro i j eqn
    by_contra ne
    exact disjoint_left.mp (roads_apart small t ne) (support i) (eqn.symm ▸ support j)
  exact roads_forbid_disk_pair small target l z edge support outer

#print axioms four_roads_original_ring
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end

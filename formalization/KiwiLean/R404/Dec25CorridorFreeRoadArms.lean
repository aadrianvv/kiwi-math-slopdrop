import KiwiLean.R404.Dec25CorridorFourRoads
import KiwiLean.R404.Dec25CorridorArmWires
import KiwiLean.R404.Dec23ClockSquareCore

/-! Four independent, alternating-color, long rectangles force an actual center-site four-spoke configuration after modification only in the free inner hole. There is no assumption concerning
a continuum four-arm amplitude, and no gluing of independent samples. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Clock Nolin KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical

private theorem turn_key {s h:ℕ}(small:h<s)(i:Fin 4){z:Site}(rad:z.1=(s:ℤ))
    (yl:-(h:ℤ)≤z.2)(yu:z.2≤h):
    (2*(i.val:ℤ)+1)*s-h≤rimKey s (turnRay i z) ∧
      rimKey s (turnRay i z)≤(2*(i.val:ℤ)+1)*s+h:=by
  fin_cases i <;> simp [turnRay,raySwap,rayNeg,orientSite,rimKey,rad] <;> (try split_ifs) <;> omega

private theorem oriented_price_color (u:Config)(i:Fin 4)(z:Site)(hz:readRoad i u z=true):
    u (turnRay i z)=parityColor true i:=by
  cases h:parityColor true i <;> simpa [readRoad,h] using hz

private theorem road_arm {a h t s:ℕ}{U:ℝ}(small:h<a)(start:a≤s)(far:s+1<a+t)
    (target:2*U≤(a:ℝ)+t)(i:Fin 4)(u:Config)(cross:u∈rayEvent a t h i):
    ∃ x:Site,latticeDist 0 (turnRay i x)=s+1 ∧ x.1=((s+1:ℕ):ℤ) ∧
      -(h:ℤ)≤x.2 ∧ x.2≤h ∧ ∃ q∈diskExit U,
      Walk (rayRoad a t h i ∩ {v|v∉boxAround 0 s ∧ u v=parityColor true i}) (turnRay i x) q:=by
  obtain ⟨l,r,left,right,p⟩:=cross
  obtain ⟨_,_,lb,ub⟩:=base_membership p.1.2
  have low:latticeDist 0 l≤s+1:=by simp only [latticeDist,sub_zero,siteRadius];omega
  have big:s+1<latticeDist 0 r:=by simp only [latticeDist,sub_zero,siteRadius];omega
  obtain ⟨x,rx,W⟩:=last_square_contact p low big
  obtain ⟨pos,_,ly,uy⟩:=base_membership W.1.1.2
  have first:x.1=((s+1:ℕ):ℤ):=by simp only [latticeDist,sub_zero,siteRadius] at rx;omega
  have turn(v:Site):latticeDist 0 (turnRay i v)=latticeDist 0 v:=by
    simp only [latticeDist,sub_zero,turnRay,siteRadius_orientSite]
  refine ⟨x,(turn x).trans rx,first,ly,uy,turnRay i r,?_,W.orient_of_mapsTo _ _ ?_⟩
  · have R : ((a+t:ℕ):ℝ)≤siteRadius (turnRay i r):=by
      rw [turnRay,siteRadius_orientSite]
      exact_mod_cast (show a+t≤siteRadius r by simp only [siteRadius];omega)
    change U≤euclideanRadius _
    push_cast at R
    linarith only [target,R,latticeRadius_le_twice_euclidean (turnRay i r)]
  intro v hv
  obtain ⟨⟨cv,box⟩,out⟩:=hv
  refine ⟨(show turnRay i (turnRay i v)∈baseRoad a t h from by
    change orientSite (raySwap i) (rayNeg i) (orientSite (raySwap i) (rayNeg i) v)∈baseRoad a t h
    rw [orientSite_involutive]
    exact box),?_,
    oriented_price_color u i v cv⟩
  change ¬latticeDist 0 (turnRay i v)≤s
  rw [turn]
  rcases out with eq|no
  · rw [eq,rx];omega
  exact fun e=>no (show v∈boxAround 0 (s+1) from e.trans (Nat.le_succ s))

theorem four_roads_free{a h t s:ℕ}{U:ℝ}
    (small:h<a)(start:a≤s)(guard:h+100<s+1)(far:s+1<a+t)
    (target:2*U≤(a:ℝ)+t):
    (⋂i:Fin 4,rayEvent a t h i)⊆freeHole s (diskExit U):=by
  intro u ok
  have one(i:Fin 4):=road_arm small start far target i u (mem_iInter.mp ok i)
  choose x rad first lo hi q hit path using one
  let P i:=rayRoad a t h i ∩ {v|v∉boxAround 0 s ∧ u v=parityColor true i}
  have ord:StrictMono (fun i=>rimKey (s+1) (turnRay i (x i))):=by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have r0:=turn_key (by omega : h<s+1) i.castSucc (first i.castSucc) (lo i.castSucc) (hi i.castSucc)
    have r1:=turn_key (by omega : h<s+1) i.succ (first i.succ) (lo i.succ) (hi i.succ)
    fin_cases i <;> norm_num at r0 r1 ⊢ <;> omega
  let cert:InnerOrdered s (diskExit U) u:={
    phase:=true,start:=fun i=>turnRay i (x i),rim:=rad,order:=ord,trace:=P,
    off:=fun i j ne=>(roads_apart small t ne).mono inter_subset_left inter_subset_left,
    color:=fun _ _ hz=>hz.2,walk:=fun i=>⟨q i,hit i,path i⟩}
  apply ordered_free_fill cert
  intro i
  have lo' :=lo i
  have hi' :=hi i
  change min (turnRay i (x i)).1.natAbs (turnRay i (x i)).2.natAbs+100<s+1
  have bound : (x i).2.natAbs ≤ h := by omega
  suffices hh : min (turnRay i (x i)).1.natAbs (turnRay i (x i)).2.natAbs ≤ (x i).2.natAbs by omega
  fin_cases i
  · exact (min_le_left _ _).trans (Int.natAbs_neg _).le
  · exact min_le_right _ _
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (Int.natAbs_neg _).le

#print axioms four_roads_free
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end

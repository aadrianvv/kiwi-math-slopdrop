import KiwiLean.R404.Dec23GPSLocalPivotArms
/-! Two halves of a *simple* path from outside to outside that enters an
inner box give two disjoint arms traversing the actual annulus. Intersecting
two half-paths at the center is harmless because that point is deleted
before the disjointness claim. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal SimpleGraph
open scoped Classical

private theorem armlet {U:Set Site}{c a b:Site}{s t:ℕ}(sp:0<s)(st:s≤t)
    (w:Walk U a b)(inner:a∈boxAround c (s-1))(outer:b∉boxAround c t):
    ∃A B,latticeDist c A=s ∧ latticeDist c B=t ∧
      Walk ((U∩(boxAround c (s-1))ᶜ)∩boxAround c t) A B:=by
  have far0:b∉boxAround c (s-1):=fun h=>outer ((show latticeDist c b≤s-1 from h).trans (by omega))
  obtain ⟨A,aa,u⟩:=after_last_inner sp w inner far0
  obtain ⟨B,bb,v⟩:=walk_first_hit_radius_prefix u (show A∈boxAround c t from aa.le.trans st) outer
  exact ⟨A,B,aa,bb,v⟩

theorem two_arms_of_transit {a b c:Site}{s t:ℕ}{U:Set Site}(sp:0<s)(st:s≤t)
    (p:latticeWalkGraph.Walk a b)(simple:p.IsPath)(covered:∀v∈p.support,v∈U)
    (left:a∉boxAround c t)(right:b∉boxAround c t)
    (through:∃z∈p.support,z∈boxAround c (s-1)):
    Nonempty (ColorArmBundle (Fin 2) (fun _=>U∩(boxAround c (s-1))ᶜ) c s t):=by
  obtain ⟨z,used,inside⟩:=through
  obtain ⟨k,atK,bound⟩:=SimpleGraph.Walk.mem_support_iff_exists_getVert.mp used
  let L:=p.getVert '' Icc 0 k
  let H:=p.getVert '' Icc k p.length
  have wL:Walk L z a:=by
    have q:=(Pivotal.walk_interval p (Nat.zero_le k) bound).symm
    rwa [atK,p.getVert_zero] at q
  have wH:Walk H z b:=by
    have q:=Pivotal.walk_interval p bound le_rfl
    rwa [atK,p.getVert_length] at q
  obtain ⟨l₁,l₂,ls,le,low⟩:=armlet sp st wL inside left
  obtain ⟨r₁,r₂,rs,re,high⟩:=armlet sp st wH inside right
  let X:=(L∩(boxAround c (s-1))ᶜ)∩boxAround c t
  let Y:=(H∩(boxAround c (s-1))ᶜ)∩boxAround c t
  have dis:Disjoint X Y:=by
    apply Set.disjoint_left.mpr
    rintro u ⟨⟨⟨i,hi,iu⟩,out⟩,_⟩ ⟨⟨⟨j,hj,ju⟩,_⟩,_⟩
    have ij:=simple.getVert_injOn (hi.2.trans bound) hj.2 (iu.trans ju.symm)
    have ik:i=k:=by have lowBound:i≤k:=hi.2;have upperBound:k≤j:=hj.1;omega
    exact out ((iu.symm.trans ((congrArg p.getVert ik).trans atK)) ▸ inside)
  have colL:X⊆(U∩(boxAround c (s-1))ᶜ)∩boxAround c t:=by
    rintro v ⟨⟨⟨i,_,rfl⟩,out⟩,inT⟩;exact ⟨⟨covered _ (p.getVert_mem_support i),out⟩,inT⟩
  have colR:Y⊆(U∩(boxAround c (s-1))ᶜ)∩boxAround c t:=by
    rintro v ⟨⟨⟨i,_,rfl⟩,out⟩,inT⟩;exact ⟨⟨covered _ (p.getVert_mem_support i),out⟩,inT⟩
  refine ⟨⟨![X,Y],![l₁,r₁],![l₂,r₂],?_,?_,?_,?_,?_⟩⟩
  · intro i j ne
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact dis
    · exact dis.symm
    · exact (ne rfl).elim
  · intro i;fin_cases i
    · exact colL
    · exact colR
  · intro i;fin_cases i
    · exact ls.le
    · exact rs.le
  · intro i;fin_cases i
    · exact le
    · exact re
  · intro i;fin_cases i
    · exact low
    · exact high

#print axioms two_arms_of_transit
end KiwiLean.R404.Triangular.ArmMenger
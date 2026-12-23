import KiwiLean.R404.Dec23SimpleRouteContacts
/-! An annulus free of cut vertices has four real arms. Once its hole
contains any cut vertex besides the pivot, two distinct simple white
crossings pass through the hole. Their four crossing segments and the
two closed separator arms in the untouched lattice give six arms. The
number of cut sites outside the local ball is entirely irrelevant. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal
open scoped Classical

theorem protected_mask_rays {c:Site}{T s t:ℕ}{w:Config}(x:Board c T)(Z:Finset (Board c T))
    {D A B:Set Site}(hit:connects D A B (update (kill Z w) x.val true))
    (miss:¬connects D A B (update (kill Z w) x.val false))
    (s3:3≤s)(st:s≤t)(room:boxAround x.val (t+1)⊆D)(away:Disjoint (boxAround x.val (t+1)) (A∪B))
    (safe:Disjoint (boxAround x.val t∩(boxAround x.val (s-1))ᶜ) (Subtype.val '' (Z:Set (Board c T)))):
    shellArms 2 w x.val s t ∧
       Nonempty (ColorArmBundle (Fin 2) (fun _=>{z|w z=false} ∩ (boxAround x.val (s-1))ᶜ) x.val s t):=by
  obtain ⟨⟨L,H,dis⟩,Cb⟩:=protected_pivot_arms (by omega:2≤t) room away hit miss
  let O:=recut (white_pair_bundle L H dis) (by omega:1<s) st
  let C:=recut (closed_pair_bundle Cb).some (by omega:2<s) st
  have eqv (y:Site)(inc:y∈boxAround x.val t)(out:y∉boxAround x.val (s-1)):
      update (kill Z w) x.val false y=w y:=by
    apply low_eq_off Z x w
    · intro eq;exact out (by rw [eq];simp [boxAround,latticeDist_self])
    · exact fun hz=>disjoint_left.mp safe ⟨inc,out⟩ hz
  let O':ColorArmBundle (Fin 2) (fun _=>openSites w ∩ (boxAround x.val (s-1))ᶜ) x.val s t:=by
    refine {O with colored:=?_}
    intro i y h
    obtain ⟨⟨a,b⟩,d⟩:=O.colored i h
    exact ⟨⟨(eqv _ d b).symm.trans a,b⟩,d⟩
  let C':ColorArmBundle (Fin 2) (fun _=>{z|w z=false} ∩ (boxAround x.val (s-1))ᶜ) x.val s t:=by
    refine {C with colored:=?_}
    intro i y h
    obtain ⟨⟨a,b⟩,d⟩:=C.colored i h
    exact ⟨⟨(eqv _ d b).symm.trans a,b⟩,d⟩
  exact ⟨⟨annularJoin O' C'⟩,⟨C'⟩⟩

theorem six_with_some_inner_cut {w:Config}{c:Site}{k r T s t:ℕ}(x:Board c T)(Z:Finset (Board c T))
    (count:Z.card+1=k)(outX:x∉Z)
    (yes:shellArms k (update w x.val true) c r T)
    (hit:connects (boxAround c T∩(boxAround c (r-1))ᶜ) (boxAround c r) {y|latticeDist c y=T}
        (update (kill Z w) x.val true))
    (miss:¬connects (boxAround c T∩(boxAround c (r-1))ᶜ) (boxAround c r) {y|latticeDist c y=T}
        (update (kill Z w) x.val false))
    (s3:3≤s)(st:s≤t)(room:boxAround x.val (t+1)⊆boxAround c T∩(boxAround c (r-1))ᶜ)
    (away:Disjoint (boxAround x.val (t+1)) (boxAround c r∪{y|latticeDist c y=T}))
    (safe:Disjoint (boxAround x.val t∩(boxAround x.val (s-1))ᶜ) (Subtype.val '' (Z:Set (Board c T))))
    (innerHit:∃z∈Z,z.val∈boxAround x.val (s-1)):
    shellArms 4 w x.val s t:=by
  obtain ⟨z,hz,zi⟩:=innerHit
  obtain ⟨hr,_⟩:=shell_iff_routes.mp yes
  let O:=(bundle_of_routes hr).some
  choose P simple inO using fun i=>exists_simple_walk (O.walk i)
  obtain ⟨e,matched⟩:=simple_route_contacts x Z count miss O P inO
  let vx:↥(contacts x Z):=⟨x.val,Finset.mem_insert_self _ _⟩
  let vz:↥(contacts x Z):=⟨z.val,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z,hz,rfl⟩)⟩
  let f:Fin 2→Fin k:=![e.symm vx,e.symm vz]
  have sep:e.symm vx≠e.symm vz:=by
    intro eq
    have vals:x.val=z.val:=congrArg (fun q:↥(contacts x Z)=>q.val) (e.symm.injective eq)
    exact outX ((Subtype.ext vals.symm:z=x) ▸ hz)
  have fInj:Injective f:=by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (sep h).elim
    · exact (sep h.symm).elim
    · rfl
  let I:=boxAround x.val (s-1)
  have xI:x.val∈I:=by simp [I,boxAround,latticeDist_self]
  have meet(i:Fin 2):∃y∈(P (f i)).support,y∈I:=by
    fin_cases i
    · exact ⟨x.val,(matched (f 0) vx).mpr (e.apply_symm_apply _),xI⟩
    · exact ⟨z.val,(matched (f 1) vz).mpr (e.apply_symm_apply _),zi⟩
  let U(i:Fin 2):=O.region (f i)
  have one(i:Fin 2):Nonempty (ColorArmBundle (Fin 2) (fun _=>U i∩Iᶜ) x.val s t):=by
    apply two_arms_of_transit (by omega) st (P (f i)) (simple _) (inO _) _ _ (meet i)
    · intro h;exact disjoint_left.mp away ((show latticeDist x.val (O.source (f i))≤t from h).trans (Nat.le_succ t)) (Or.inl (O.starts _))
    · intro h;exact disjoint_left.mp away ((show latticeDist x.val (O.target (f i))≤t from h).trans (Nat.le_succ t)) (Or.inr (O.ends _))
  let C:=dualTransit (U:=U) (fun _ _ d=>O.disjoint (fun h=>d (fInj h))) (fun i=>(one i).some)
  let W:ColorArmBundle (Fin 4) (fun _=>openSites w∩Iᶜ) x.val s t:=by
    refine {C with colored:=?_}
    intro i y hy
    obtain ⟨⟨reg,out⟩,inT⟩:=C.colored i hy
    obtain ⟨m,hm⟩:=mem_iUnion.mp reg
    have ne:y≠x.val:=fun eq=>out (by rw [eq];exact xI)
    have white:=((O.colored (f m) hm).1).1
    exact ⟨⟨by simpa only [openSites,mem_ofPred_eq,Function.update_of_ne ne] using white,out⟩,inT⟩
  exact ⟨annularJoin W (protected_mask_rays x Z hit miss s3 st room away safe).2.some⟩

#print axioms protected_mask_rays
#print axioms six_with_some_inner_cut
end KiwiLean.R404.Triangular.ArmMenger
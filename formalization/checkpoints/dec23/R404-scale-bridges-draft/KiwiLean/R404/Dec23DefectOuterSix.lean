import KiwiLean.R404.Dec23MaskedCyclicArms
import KiwiLean.R404.Dec23AnnularTransitBundles
/-! Remove the single Menger defect without union over its location. For
a ball surrounding the defect, each original disjoint open route must
visit that inner ball, since otherwise it survives in the disconnected
masked lower configuration. Both its halves cross the outer annulus.
This gives four genuine disjoint open arms there, in addition to the two
genuine closed ones. The statement concerns the unmodified site law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal
open scoped Classical

def shellArms (k:ℕ)(w:Config)(x:Site)(s t:ℕ):Prop:=
  Nonempty (ColorArmBundle (Fin k⊕Fin 2) (fun i=>pivotalColors w i ∩ (boxAround x (s-1))ᶜ) x s t)

theorem low_eq_off {c:Site}{t:ℕ}(Z:Finset (Board c t))(x:Board c t)(w:Config){y:Site}
    (xy:y≠x.val)(off:y∉Subtype.val '' (Z:Set (Board c t))):
    (update (kill Z w) x.val false) y =w y:=by simp [kill,Function.update_of_ne xy,off]

theorem outer_four_open {w:Config}{c:Site}{T s t:ℕ}(x:Board c T)(Z:Finset (Board c T))
    (O:ColorArmBundle (Fin 2) (fun _=>openSites (update w x.val true)) c 1 T)
    (miss:¬connects (boxAround c T) (boxAround c 1) {y|latticeDist c y=T} (update (kill Z w) x.val false))
    (allZ:Subtype.val '' (Z:Set (Board c T))⊆boxAround x.val (s-1))
    (sp:0<s)(st:s≤t)(away:Disjoint (boxAround x.val (t+1)) (boxAround c 1∪{y|latticeDist c y=T})):
    Nonempty (ColorArmBundle (Fin 4) (fun _=>openSites w ∩ (boxAround x.val (s-1))ᶜ) x.val s t):=by
  let I:=boxAround x.val (s-1)
  have xc:x.val∈I:=by simp [I,boxAround,latticeDist_self]
  have sourceFar(i:Fin 2):O.source i∉boxAround x.val t:=fun hx=>disjoint_left.mp away
    ((show latticeDist x.val (O.source i)≤t from hx).trans (Nat.le_succ t)) (Or.inl (O.starts i))
  have targetFar(i:Fin 2):O.target i∉boxAround x.val t:=fun hx=>disjoint_left.mp away
    ((show latticeDist x.val (O.target i)≤t from hx).trans (Nat.le_succ t)) (Or.inr (O.ends i))
  have arm(i:Fin 2):Nonempty (ColorArmBundle (Fin 2) (fun _=>O.region i∩Iᶜ) x.val s t):=by
    obtain ⟨p,simple,cov⟩:=exists_simple_walk (O.walk i)
    apply two_arms_of_transit sp st p simple cov (sourceFar i) (targetFar i)
    by_contra! h
    apply miss
    refine ⟨O.source i,O.starts i,O.target i,O.ends i,?_⟩
    have chain:Walk (openSites (update (kill Z w) x.val false)∩boxAround c T) (p.getVert 0) (p.getVert p.length):=by
      apply (walk_interval p (Nat.zero_le p.length) le_rfl).mono
      rintro y ⟨j,_,rfl⟩
      have supported:=p.getVert_mem_support j
      have out:p.getVert j∉I:=h (p.getVert j) supported
      have ne:p.getVert j≠x.val:=fun e=>out (by simpa only [e] using xc)
      have uw:=O.colored i (cov _ supported)
      refine ⟨?_,uw.2⟩
      change update (kill Z w) x.val false (p.getVert j)=true
      rw [low_eq_off Z x w ne (fun q=>out (allZ q))]
      simpa only [openSites,mem_ofPred_eq,Function.update_of_ne ne] using uw.1
    simpa only [p.getVert_zero,p.getVert_length] using chain
  let W:=dualTransit O.disjoint (fun i=>(arm i).some)
  refine ⟨{W with colored:=?_}⟩
  intro i y hy
  obtain ⟨⟨insideU,out⟩,fin⟩ := W.colored i hy
  obtain ⟨j,uj⟩:=mem_iUnion.mp insideU
  have ne:y≠x.val:=fun e=>out (by simpa only [e] using xc)
  exact ⟨⟨by simpa only [openSites,mem_ofPred_eq,Function.update_of_ne ne] using (O.colored j uj).1,out⟩,fin⟩

theorem outward_six {w:Config}{c:Site}{T s t:ℕ}(x:Board c T)(Z:Finset (Board c T))
    (yes:FourBox (update w x.val true) c T)
    (hit:connects (boxAround c T) (boxAround c 1) {y|latticeDist c y=T} (update (kill Z w) x.val true))
    (miss:¬connects (boxAround c T) (boxAround c 1) {y|latticeDist c y=T} (update (kill Z w) x.val false))
    (allZ:Subtype.val '' (Z:Set (Board c T))⊆boxAround x.val (s-1))(s3:3≤s)(st:s≤t)
    (room:boxAround x.val (t+1)⊆boxAround c T)
    (away:Disjoint (boxAround x.val (t+1)) (boxAround c 1∪{y|latticeDist c y=T})):
    shellArms 4 w x.val s t:=by
  obtain ⟨⟨O⟩,_⟩:=four_iff_two_pairs.mp yes
  obtain ⟨B⟩:=outer_four_open x Z O miss allZ (by omega) st away
  obtain ⟨S⟩:=closed_pair_bundle (protected_pivot_arms (by omega:2≤t) room away hit miss).2
  let C:=recut S (by omega:2<s) st
  let C':ColorArmBundle (Fin 2) (fun _=>{z|w z=false} ∩ (boxAround x.val (s-1))ᶜ) x.val s t:=by
    refine {C with colored:=?_}
    intro i y hz
    have e:=C.colored i hz
    have ne:y≠x.val:=by
      intro eq;apply e.1.2;rw [eq];simp [boxAround,latticeDist_self]
    refine ⟨⟨?_,e.1.2⟩,e.2⟩
    change w y=false
    exact (low_eq_off Z x w ne (fun h=>e.1.2 (allZ h))).symm.trans e.1.1
  exact ⟨annularJoin B C'⟩

#print axioms outer_four_open
#print axioms outward_six
end KiwiLean.R404.Triangular.ArmMenger
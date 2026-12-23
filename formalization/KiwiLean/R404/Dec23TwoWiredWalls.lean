import KiwiLean.R404.Dec23InnerWallPortals
import KiwiLean.R404.Dec23CoreMaskedArms
import KiwiLean.R404.Dec23AnnularTransitBundles
/-! Close all cut defects, then wire *only* sites strictly outside the
original annulus. Every closed separating arm is still an original site
inside its genuine domain. One real open arm comes from any far original
terminal, not from either artificial wired component. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal
open scoped Classical

theorem flood_far_target {c:Site}{T n:ℕ}{S:Set Site}{w:Config}(within:S⊆boxAround c T)(np:0<n):
    connects (boxAround c T) S {y|latticeDist c y=T} w ↔
    connects univ S {y|latticeDist c y=T+n} (flood (boxAround c T) w):=by
  let D:=boxAround c T
  constructor
  · rintro ⟨a,ha,b,hb,path⟩
    obtain ⟨y,far,tail⟩:=outward_walk hb n
    refine ⟨a,ha,y,far,(path.mono ?_).trans (tail.mono ?_)⟩
    · intro z hz
      exact ⟨by simpa only [openSites,mem_ofPred_eq,flood,ite_eq_left hz.2] using hz.1,mem_univ _⟩
    · intro z hz
      refine ⟨?_,mem_univ _⟩
      rcases hz with eq|out
      · subst z
        have h:=path.target_mem
        simpa only [openSites,mem_ofPred_eq,flood,ite_eq_left h.2] using h.1
      · simp only [openSites,mem_ofPred_eq,flood,ite_eq_right out]
  · rintro ⟨a,ha,b,hb,path⟩
    obtain ⟨z,far,part⟩:=walk_first_hit_radius_prefix path (within ha)
      (show b∉D by intro h;have hi:latticeDist c b≤T:=h;have ho:latticeDist c b=T+n:=hb;omega)
    refine ⟨a,ha,z,far,part.mono ?_⟩
    intro y hy
    exact ⟨by simpa only [openSites,mem_ofPred_eq,flood,ite_eq_left hy.2] using hy.1.1,hy.2⟩

theorem flood_flood (D H:Set Site)(w:Config):flood D (flood H w)=flood (D∩H) w:=by
  funext y
  by_cases d:y∈D <;> by_cases h:y∈H <;> simp [flood,d,h]

theorem fully_wired_annulus {c:Site}{r T n:ℕ}{w:Config}(rp:0<r)(rT:r≤T)(np:0<n):
    connects (boxAround c T∩(boxAround c (r-1))ᶜ) (boxAround c r) {y|latticeDist c y=T} w ↔
    connects univ (innerPort c r) {y|latticeDist c y=T+n}
      (flood (boxAround c T∩(boxAround c (r-1))ᶜ) w):=by
  have within:innerPort c r⊆boxAround c T:=fun _ h=>(show latticeDist c _≤r from port_in_box c r h).trans rT
  rw [wired_inner_equivalence rp rT,flood_far_target within np,flood_flood]

theorem genuine_far_terminal {w:Config}{c:Site}{T s t:ℕ}(x:Board c T)(Z:Finset (Board c T)){D A B:Set Site}
    (hit:connects D A B (update (kill Z w) x.val true))(miss:¬connects D A B (update (kill Z w) x.val false))
    (s2:2≤s)(st:s≤t)(far:Disjoint (boxAround x.val t) A ∨ Disjoint (boxAround x.val t) B):
    Nonempty (ColorArmBundle Unit (fun _=>openSites w∩(boxAround x.val (s-1))ᶜ) x.val s t):=by
  obtain ⟨a,ha,b,hb,path⟩:=hit
  obtain ⟨p,simple,cov⟩:=exists_simple_walk path
  have fixed (v:Site)(used:v∈p.support)(ne:v≠x.val):(kill Z w) v=true ∧ v∈D:=by
    obtain ⟨op,inside⟩:=cov v used
    exact ⟨by simpa only [openSites,mem_ofPred_eq,Function.update_of_ne ne] using op,inside⟩
  have passes:x.val∈p.support:=by
    by_contra absent
    apply miss
    refine ⟨a,ha,b,hb,?_⟩
    have chain:Walk (openSites (update (kill Z w) x.val false)∩D) (p.getVert 0) (p.getVert p.length):=by
      apply (walk_interval p (Nat.zero_le p.length) le_rfl).mono
      rintro _ ⟨i,_,rfl⟩
      have ne:p.getVert i≠x.val:=fun e=>absent (e ▸ p.getVert_mem_support i)
      obtain ⟨op,d⟩:=fixed _ (p.getVert_mem_support i) ne
      refine ⟨?_,d⟩
      change update (kill Z w) x.val false (p.getVert i)=true
      rw [Function.update_of_ne ne];exact op
    simpa only [p.getVert_zero,p.getVert_length] using chain
  let P:ThroughPath x.val w:=⟨a,b,p,simple,passes,by
    intro y hy ne
    have op:=(fixed y hy ne).1
    by_cases hz:y∈Subtype.val '' (Z:Set (Board c T))
    · simp [kill,hz] at op
    · simpa only [kill,ite_eq_right hz,openSites,mem_ofPred_eq] using op⟩
  have extreme:P.start∉boxAround x.val t ∨ P.stop∉boxAround x.val t:=by
    rcases far with f|f
    · exact Or.inl (fun h=>disjoint_left.mp f h ha)
    · exact Or.inr (fun h=>disjoint_left.mp f h hb)
  obtain ⟨fl⟩:=P.one_flank (by omega) extreme
  exact ⟨recut (white_single_bundle fl) (by omega:1<s) st⟩

theorem true_three_near_either_wall {w:Config}{c:Site}{r T s t:ℕ}(x:Board c T)(Z:Finset (Board c T))
    (rp:0<r)(rT:r≤T)(inside:x.val∉boxAround c (r-1))
    (hit:connects (boxAround c T∩(boxAround c (r-1))ᶜ) (boxAround c r) {y|latticeDist c y=T} (update (kill Z w) x.val true))
    (miss:¬connects (boxAround c T∩(boxAround c (r-1))ᶜ) (boxAround c r) {y|latticeDist c y=T} (update (kill Z w) x.val false))
    (s3:3≤s)(st:s≤t)(ports:Disjoint (boxAround x.val (t+1)) (innerPort c r))
    (far:Disjoint (boxAround x.val t) (boxAround c r) ∨ Disjoint (boxAround x.val t) {y|latticeDist c y=T})
    (safe:Disjoint (boxAround x.val t∩(boxAround x.val (s-1))ᶜ) (Subtype.val '' (Z:Set (Board c T)))):
    ThreeAnnulus w x.val s t:=by
  let D:=boxAround c T∩(boxAround c (r-1))ᶜ
  let F:=flood D (kill Z w)
  have extend(b:Bool):connects D (boxAround c r) {y|latticeDist c y=T} (update (kill Z w) x.val b) ↔
      connects univ (innerPort c r) {y|latticeDist c y=T+(t+2)} (update F x.val b):=by
    have H:=fully_wired_annulus (c:=c) (w:=update (kill Z w) x.val b) rp rT (by omega:0<t+2)
    rwa [flood_update (show x.val∈D from ⟨x.property,inside⟩)] at H
  have away:Disjoint (boxAround x.val (t+1)) (innerPort c r ∪ {y|latticeDist c y=T+(t+2)}):=by
    apply disjoint_left.mpr
    intro y h hy
    rcases hy with port|wall
    · exact disjoint_left.mp ports h port
    · have l:=latticeDist_triangle c x.val y
      have d:latticeDist x.val y≤t+1:=h
      have dx:latticeDist c x.val≤T:=x.property
      change latticeDist c y=T+(t+2) at wall
      omega
  obtain ⟨pair⟩:=closed_pair_bundle (protected_pivot_arms (by omega:2≤t) (subset_univ _) away ((extend true).mp hit) (fun h=>miss ((extend false).mpr h))).2
  let C:=recut pair (by omega:2<s) st
  let K:ColorArmBundle (Fin 2) (fun _=>{z|w z=false} ∩ (boxAround x.val (s-1))ᶜ) x.val s t:=by
    refine {C with colored:=?_}
    intro i y hy
    obtain ⟨⟨col,out⟩,inT⟩:=C.colored i hy
    have ne:y≠x.val:=fun e=>out (by rw [e];simp [boxAround,latticeDist_self])
    have off:y∉Subtype.val '' (Z:Set (Board c T)):=fun hz=>disjoint_left.mp safe ⟨inT,out⟩ hz
    have black:F y=false:=by simpa only [mem_ofPred_eq,Function.update_of_ne ne] using col
    have inD:y∈D:=by by_contra absent;simp [F,flood,absent] at black
    have trueBlack:w y=false:=by simpa only [F,flood,ite_eq_left inD,kill,ite_eq_right off] using black
    exact ⟨⟨trueBlack,out⟩,inT⟩
  exact ⟨annularJoin (genuine_far_terminal x Z hit miss (by omega) st far).some K⟩

#print axioms fully_wired_annulus
#print axioms true_three_near_either_wall
end KiwiLean.R404.Triangular.ArmMenger
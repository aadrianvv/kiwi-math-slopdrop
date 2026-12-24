import KiwiLean.R404.Dec23PhysicalOneDefect
import KiwiLean.R404.Dec23RetagRoutes
import KiwiLean.R404.Dec23GPSLocalPivotArms
import KiwiLean.R404.TriangularContourBoxes
import KiwiLean.R404.Dec23AnnularTransitBundles
/-! Close the one exceptional *actual* occupied vertex outside the pivot.
All protected boxes then carry bona fide alternating-type open/closed
flanks in that single-defect field. In a box not reaching the exception,
the original field and this field agree exactly. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Relation VertexMenger Pivotal GPSLocal
open scoped Classical

def kill {c:Site}{t:ℕ}(Z:Finset (Board c t))(w:Config):Config:=
  fun y=>if y∈Subtype.val '' (Z:Set (Board c t)) then false else w y

theorem usable_kill {c:Site}{t:ℕ}(Z:Finset (Board c t))(w:Config):
    usable c t (openSites (kill Z w))=usable c t (openSites w)\(Z:Set (Board c t)):=by
  ext x
  by_cases z:x∈Z <;> simp [usable,openSites,kill,z]

theorem commute_kill {c:Site}{t:ℕ}{Z:Finset (Board c t)}{x:Board c t}(out:x∉Z)(w:Config)(b:Bool):
    kill Z (update w x.val b)=update (kill Z w) x.val b:=by
  funext y
  by_cases q:y=x.val
  · subst y
    have non:x.val∉Subtype.val '' (Z:Set (Board c t)):=by rintro ⟨z,h,e⟩;exact out ((Subtype.ext e:z=x) ▸ h)
    simp [kill,non]
  · simp only [kill,Function.update_of_ne q]

theorem one_iff_connects {w:Config}{c:Site}{r t:ℕ}:
    routes 1 c r t (openSites w) ↔ connects (boxAround c t) (boxAround c r) {y|latticeDist c y=t} w:=by
  constructor
  · intro h;obtain ⟨W⟩:=bundle_of_routes h
    exact ⟨W.source 0,W.starts 0,W.target 0,W.ends 0,(W.walk 0).mono (W.colored 0)⟩
  · rintro ⟨x,hx,y,hy,wk⟩
    apply routes_of_bundle
    refine ⟨fun _=>openSites w∩boxAround c t,fun _=>x,fun _=>y,?_,fun _=>Subset.rfl,fun _=>hx,fun _=>hy,fun _=>wk⟩
    intro i j ne;exact (ne (Subsingleton.elim _ _)).elim

theorem avoid_iff_masked_connects {w:Config}{c:Site}{r t:ℕ}(Z:Finset (Board c t)):
    avoidTrack edges (inner c r t) (outer c t) (usable c t (openSites w)) Z ↔
    connects (boxAround c t) (boxAround c r) {y|latticeDist c y=t} (kill Z w):=by
  rw [←one_iff_connects,avoid_iff_one,routes,usable_kill]

theorem real_pivot_in_one_defect_field {w:Config}{c:Site}{t:ℕ}(x:Board c t)
    (yes:FourBox (update w x.val true) c t)(no:¬FourBox (update w x.val false) c t):
    ∃Z:Finset (Board c t),Z.card≤1 ∧ x∉Z ∧ (∀y∈Z,w y.val=true) ∧
      connects (boxAround c t) (boxAround c 1) {y|latticeDist c y=t} (update (kill Z w) x.val true) ∧
      ¬connects (boxAround c t) (boxAround c 1) {y|latticeDist c y=t} (update (kill Z w) x.val false):=by
  obtain ⟨Z,zl,sub,hit,miss⟩:=positive_pivot_one_defect x yes no
  have out:x∉Z:=by intro hz;have red:=sub hz;simp [usable,openSites] at red
  have up:usable c t (openSites (update w x.val true))=insert x (usable c t (openSites (update w x.val false))):=by
    ext z;by_cases eq:z=x
    · subst z;simp [usable,openSites]
    · have diff:z.val≠x.val:=fun e=>eq (Subtype.ext e)
      simp [usable,openSites,eq,Function.update_of_ne diff]
  rw [←up] at hit
  rw [avoid_iff_masked_connects,commute_kill out] at hit miss
  refine ⟨Z,zl,out,?_,hit,miss⟩
  intro z hz
  have ne:z.val≠x.val:=fun eq=>out ((Subtype.ext eq:z=x) ▸ hz)
  simpa only [usable,openSites,Set.mem_ofPred_eq,Function.update_of_ne ne] using sub hz

theorem two_pairs_force_local_arms_with_one_defect {w:Config}{c:Site}{t s:ℕ}(x:Board c t)
    (yes:FourBox (update w x.val true) c t)(no:¬FourBox (update w x.val false) c t)
    (s2:2≤s)(room:boxAround x.val (s+1)⊆boxAround c t)
    (away:Disjoint (boxAround x.val (s+1)) (boxAround c 1∪{y|latticeDist c y=t})):
    ∃Z:Finset (Board c t),Z.card≤1 ∧ x∉Z ∧ (∀y∈Z,w y.val=true) ∧
      (∃L H:OpenFlank (update (kill Z w) x.val false) x.val s,Disjoint L.region H.region) ∧
      TwoClosedArms (update (kill Z w) x.val false) x.val 2 s:=by
  obtain ⟨Z,zl,out,actual,pos,neg⟩:=real_pivot_in_one_defect_field x yes no
  exact ⟨Z,zl,out,actual,protected_pivot_arms s2 room away pos neg⟩


#print axioms real_pivot_in_one_defect_field
#print axioms two_pairs_force_local_arms_with_one_defect
end KiwiLean.R404.Triangular.ArmMenger
/-! Flooding every site strictly outside a square, while retaining its
true boundary bits, trades the first-hit target for any farther shell.
This makes closed separator flanks true inside the original board, not
artificial boundary arcs. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal
open scoped Classical

theorem outward_step (c z:Site):∃y,adjacent z y ∧ latticeDist c y=latticeDist c z+1:=by
  have step(d:ℤ):∃e:ℤ,|e|=1 ∧ (d+e).natAbs=d.natAbs+1:=by
    cases d with
    | ofNat n=>exact ⟨1,by norm_num,rfl⟩
    | negSucc n=>exact ⟨-1,by norm_num,by simp;omega⟩
  let a:=(z.1-c.1).natAbs
  let b:=(z.2-c.2).natAbs
  rcases le_total b a with h|h
  · obtain ⟨e,unit,push⟩:=step (z.1-c.1)
    refine ⟨(z.1+e,z.2),Or.inl ⟨by simpa only [add_sub_cancel_left] using unit,rfl⟩,?_⟩
    change max (z.1+e-c.1).natAbs b=max a b +1
    rw [show z.1+e-c.1=(z.1-c.1)+e by ring,push,max_eq_left h,max_eq_left (h.trans (Nat.le_succ a))]
  · obtain ⟨e,unit,push⟩:=step (z.2-c.2)
    refine ⟨(z.1,z.2+e),Or.inr (Or.inl ⟨rfl,by simpa only [add_sub_cancel_left] using unit⟩),?_⟩
    change max a (z.2+e-c.2).natAbs=max a b+1
    rw [show z.2+e-c.2=(z.2-c.2)+e by ring,push,max_eq_right h,max_eq_right (h.trans (Nat.le_succ b))]

theorem outward_walk {c b:Site}{T:ℕ}(bd:latticeDist c b=T)(n:ℕ):
    ∃y,latticeDist c y=T+n ∧ Walk (insert b (boxAround c T)ᶜ) b y:=by
  induction n with
  | zero=>exact ⟨b,by simpa only [add_zero] using bd,Walk.refl (mem_insert _ _)⟩
  | succ n ih=>
    obtain ⟨z,dist,path⟩:=ih
    obtain ⟨y,edge,far⟩:=outward_step c z
    refine ⟨y,by omega,path.tail edge (Or.inr ?_)⟩
    change ¬latticeDist c y≤T
    omega

def flood (D:Set Site)(w:Config):Config:=fun y=>if y∈D then w y else true

theorem flood_update {D:Set Site}{x:Site}(mem:x∈D)(w:Config)(b:Bool):
    flood D (update w x b)=update (flood D w) x b:=by
  funext y
  by_cases eq:y=x
  · subst y;simp [flood,mem]
  · simp only [flood,Function.update_of_ne eq]

theorem flood_extends_target {c:Site}{T n:ℕ}{w:Config}(t1:1≤T)(np:0<n):
    connects (boxAround c T) (boxAround c 1) {y|latticeDist c y=T} w ↔
    connects univ (boxAround c 1) {y|latticeDist c y=T+n} (flood (boxAround c T) w):=by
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
    obtain ⟨z,far,part⟩:=walk_first_hit_radius_prefix path (show a∈D from (show latticeDist c a≤1 from ha).trans t1)
      (show b∉D by intro h;have hi:latticeDist c b≤T:=h;have ho:latticeDist c b=T+n:=hb;omega)
    refine ⟨a,ha,z,far,part.mono ?_⟩
    intro y hy
    exact ⟨by simpa only [openSites,mem_ofPred_eq,flood,ite_eq_left hy.2] using hy.1.1,hy.2⟩

#print axioms outward_walk
#print axioms flood_extends_target
end KiwiLean.R404.Triangular.ArmMenger

/-! Wire the *strict* inner square, leaving every original boundary
bit untouched. The four corners can have no shorter-radius lattice
neighbor, so keep them as explicit source portals. This removes the
hypothetical half-plane arm input beside an inner annular edge. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal
open scoped Classical

def wallCorners (c:Site)(r:ℕ):Set Site:={z|(z.1-c.1).natAbs=r ∧ (z.2-c.2).natAbs=r}
def innerPort (c:Site)(r:ℕ):Set Site:=insert c (wallCorners c r)

theorem port_in_box (c:Site)(r:ℕ):innerPort c r⊆boxAround c r:=by
  rintro z (eq|corner)
  · subst z;simp [boxAround,latticeDist_self]
  · change max (z.1-c.1).natAbs (z.2-c.2).natAbs≤r
    rw [corner.1,corner.2,max_self]

theorem inward_noncorner {c z:Site}{r:ℕ}(rp:0<r)(wall:latticeDist c z=r)(regular:z∉wallCorners c r):
    ∃y∈boxAround c (r-1),adjacent y z:=by
  have step(d:ℤ)(dp:0<d.natAbs):∃e:ℤ,|e|=1 ∧ (d+e).natAbs+1=d.natAbs:=by
    cases d with
    | ofNat n=>
      cases n with
      | zero=>exact (Nat.not_lt_zero _ dp).elim
      | succ n=>refine ⟨-1,by norm_num,?_⟩
                rw [show (Int.ofNat (n+1))+(-1)=(n:ℤ) by change ((n+1:ℕ):ℤ)+(-1)=(n:ℤ);push_cast;ring];rfl
    | negSucc n=>exact ⟨1,by norm_num,by omega⟩
  let a:=(z.1-c.1).natAbs
  let b:=(z.2-c.2).natAbs
  change max a b=r at wall
  by_cases amax:a=r
  · have bl:b<r:=lt_of_le_of_ne ((le_max_right _ _).trans wall.le) (fun h=>regular ⟨amax,h⟩)
    obtain ⟨e,unit,less⟩:=step (z.1-c.1) (show 0<a by omega)
    refine ⟨(z.1+e,z.2),?_,adjacent_symm (Or.inl ⟨by simpa only [add_sub_cancel_left] using unit,rfl⟩)⟩
    change max (z.1+e-c.1).natAbs b≤r-1
    rw [show z.1+e-c.1=z.1-c.1+e by ring]
    have le:(z.1-c.1+e).natAbs+1=a:=less
    exact max_le (by omega) (by omega)
  · have al:a<r:=lt_of_le_of_ne ((le_max_left _ _).trans wall.le) amax
    have bm:b=r:=by omega
    obtain ⟨e,unit,less⟩:=step (z.2-c.2) (show 0<b by omega)
    refine ⟨(z.1,z.2+e),?_,adjacent_symm (Or.inr (Or.inl ⟨rfl,by simpa only [add_sub_cancel_left] using unit⟩))⟩
    change max a (z.2+e-c.2).natAbs≤r-1
    rw [show z.2+e-c.2=z.2-c.2+e by ring]
    have le:(z.2-c.2+e).natAbs+1=b:=less
    exact max_le (by omega) (by omega)

theorem last_inner_or_wall {c a b:Site}{r:ℕ}{U:Set Site}(rp:0<r)(W:Walk U a b)
    (start:a∈boxAround c r)(finish:b∉boxAround c (r-1)):
    ∃z∈boxAround c r,Walk (U∩(boxAround c (r-1))ᶜ) z b:=by
  obtain ⟨first,path⟩:=W
  have pass(y:Site)(p:Relation.ReflTransGen (fun u v=>adjacent u v ∧ v∈U) a y):
      y∈boxAround c (r-1) ∨ ∃z∈boxAround c r,Walk (U∩(boxAround c (r-1))ᶜ) z y:=by
    induction p with
    | refl=>
      by_cases inside:a∈boxAround c (r-1)
      · exact Or.inl inside
      · exact Or.inr ⟨a,start,Walk.refl ⟨first,inside⟩⟩
    | @tail x y _ edge ih=>
      by_cases inside:y∈boxAround c (r-1)
      · exact Or.inl inside
      · apply Or.inr
        rcases ih with prev|⟨z,hz,walk⟩
        · have step:=(latticeDist_triangle c x y).trans
            (Nat.add_le_add (show latticeDist c x≤r-1 from prev) (adjacent_latticeDist_le_one edge.1))
          exact ⟨y,(show latticeDist c y≤r by omega),Walk.refl ⟨edge.2,inside⟩⟩
        · exact ⟨z,hz,walk.tail edge.1 ⟨edge.2,inside⟩⟩
  exact (pass b path).resolve_left finish

theorem wired_inner_equivalence {c:Site}{r T:ℕ}{w:Config}(rp:0<r)(rT:r≤T):
    connects (boxAround c T∩(boxAround c (r-1))ᶜ) (boxAround c r) {y|latticeDist c y=T} w ↔
    connects (boxAround c T) (innerPort c r) {y|latticeDist c y=T} (flood (boxAround c (r-1))ᶜ w):=by
  let H:=boxAround c (r-1)
  let D:=boxAround c T
  have subsetHD:H⊆D:=fun y hy=>(show latticeDist c y≤r-1 from hy).trans (by omega)
  constructor
  · rintro ⟨a,hs,b,hb,path⟩
    let V:=openSites (flood Hᶜ w)∩D
    have trueWalk:Walk V a b:=path.mono (by
      rintro y ⟨wl,inD,off⟩
      refine ⟨?_,inD⟩
      simp only [openSites,mem_ofPred_eq,flood]
      split
      · exact wl
      · exact wl)
    by_cases corner:a∈wallCorners c r
    · exact ⟨a,Or.inr corner,b,hb,trueWalk⟩
    have as_:latticeDist c a=r:=by
      have up:latticeDist c a≤r:=hs
      have low:¬latticeDist c a≤r-1:=path.1.2.2
      omega
    obtain ⟨u,inner,step⟩:=inward_noncorner rp as_ corner
    have center:c∈H:=by simp [H,boxAround,latticeDist_self]
    have floodYes:H⊆V:=by
      intro y hy
      refine ⟨?_,subsetHD hy⟩
      simp only [openSites,mem_ofPred_eq,flood]
      split
      · rename_i h;exact (h hy).elim
      · rfl
    have reach:=((walk_boxAround center inner).mono floodYes).tail step trueWalk.1
    exact ⟨c,Or.inl rfl,b,hb,reach.trans trueWalk⟩
  · rintro ⟨a,port,b,hb,path⟩
    have fo:b∉H:=by change ¬latticeDist c b≤r-1;change latticeDist c b=T at hb;omega
    obtain ⟨z,s,trace⟩:=last_inner_or_wall rp path (port_in_box c r port) fo
    refine ⟨z,s,b,hb,trace.mono ?_⟩
    rintro y ⟨⟨wl,inD⟩,off⟩
    exact ⟨by simpa only [openSites,mem_ofPred_eq,flood,ite_eq_left off] using wl,inD,off⟩

#print axioms inward_noncorner
#print axioms wired_inner_equivalence
end KiwiLean.R404.Triangular.ArmMenger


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

/-! Genuine three-arm flanks up to the original outer edge of the
unordered four-box test. The centre hole is not changed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal
open scoped Classical

theorem boundary_three_away_defect {w:Config}{c:Site}{T s t:ℕ}(x:Board c T)(Z:Finset (Board c T))
    (hit:connects (boxAround c T) (boxAround c 1) {y|latticeDist c y=T} (update (kill Z w) x.val true))
    (miss:¬connects (boxAround c T) (boxAround c 1) {y|latticeDist c y=T} (update (kill Z w) x.val false))
    (T1:1≤T)(s3:3≤s)(st:s≤t)(far:t+2<latticeDist c x.val)
    (safe:Disjoint (boxAround x.val t∩(boxAround x.val (s-1))ᶜ) (Subtype.val '' (Z:Set (Board c T)))):
    ThreeAnnulus w x.val s t:=by
  let D:=boxAround c T
  let R:=t+2
  let field:=flood D (kill Z w)
  have extend(b:Bool):connects D (boxAround c 1) {y|latticeDist c y=T} (update (kill Z w) x.val b) ↔
      connects univ (boxAround c 1) {y|latticeDist c y=T+R} (update field x.val b):=by
    have Q:=flood_extends_target (c:=c) (w:=update (kill Z w) x.val b) T1 (show 0<R by dsimp only [R];omega)
    rwa [flood_update x.property] at Q
  have away:Disjoint (boxAround x.val (t+1)) (boxAround c 1∪{y|latticeDist c y=T+R}):=by
    apply disjoint_left.mpr
    intro y inY side
    have d:latticeDist x.val y≤t+1:=inY
    rcases side with part|part
    · have h:=latticeDist_triangle c y x.val
      rw [latticeDist_comm y x.val] at h
      have small:latticeDist c y≤1:=part
      omega
    · have h:=latticeDist_triangle c x.val y
      have small:latticeDist c x.val≤T:=x.property
      have goal:latticeDist c y=T+(t+2):=part
      omega
  obtain ⟨Q⟩:=closed_pair_bundle (protected_pivot_arms (by omega:2≤t) (subset_univ _) away ((extend true).mp hit) (fun h=>miss ((extend false).mpr h))).2
  let C:=recut Q (by omega:2<s) st
  have black:Nonempty (ColorArmBundle (Fin 2) (fun _=>{z|w z=false} ∩ (boxAround x.val (s-1))ᶜ) x.val s t):=by
    refine ⟨{C with colored:=?_}⟩
    intro i y hy
    have h:=C.colored i hy
    have ne:y≠x.val:=by intro e;apply h.1.2;rw [e];simp [boxAround,latticeDist_self]
    have off:y∉Subtype.val '' (Z:Set (Board c T)):=fun hz=>disjoint_left.mp safe ⟨h.2,h.1.2⟩ hz
    have black:field y=false:=by simpa only [mem_ofPred_eq,Function.update_of_ne ne] using h.1.1
    have inside:y∈D:=by
      by_contra absent
      simp [field,flood,absent] at black
    have trueBlack:w y=false:=by simpa only [field,flood,ite_eq_left inside,kill,ite_eq_right off] using black
    exact ⟨⟨trueBlack,h.1.2⟩,h.2⟩
  have originalFar:Disjoint (boxAround x.val t) (boxAround c 1):=by
    apply disjoint_left.mpr
    intro y hy hb
    exact disjoint_left.mp away ((show latticeDist x.val y≤t from hy).trans (Nat.le_succ t)) (Or.inl hb)
  obtain ⟨A⟩:=genuine_far_terminal x Z hit miss (by omega) st (Or.inl originalFar)
  exact ⟨annularJoin A black.some⟩

#print axioms boundary_three_away_defect
end KiwiLean.R404.Triangular.ArmMenger
import KiwiLean.R404.Dec23PhysicalOneDefect
import KiwiLean.R404.Dec23RetagRoutes
import KiwiLean.R404.Dec23GPSLocalPivotArms
import KiwiLean.R404.Dec23AnnularTransitBundles
import KiwiLean.R404.TriangularPivotalArmEvents
import KiwiLean.R404.TriangularArmIndependence
import KiwiLean.R404.TriangularFreshTrialProbability
import Mathlib.Data.Nat.Log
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

/-! Genuine spatial classification of an unordered four-event pivot. On
every annulus protected from the original two terminals, the single
Menger witness forces an inner 2+2 shell when its site is still outside
the region, and a 4+2 shell once swept into the hole. Thus a dyadic split
needs no union over points at the transition length. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal
open scoped Classical

theorem inward_four {w:Config}{c:Site}{T s t:ℕ}(x:Board c T)(Z:Finset (Board c T))
    (hit:connects (boxAround c T) (boxAround c 1) {y|latticeDist c y=T} (update (kill Z w) x.val true))
    (miss:¬connects (boxAround c T) (boxAround c 1) {y|latticeDist c y=T} (update (kill Z w) x.val false))
    (defectFar:Disjoint (boxAround x.val t) (Subtype.val '' (Z:Set (Board c T))))
    (s3:3≤s)(st:s≤t)(room:boxAround x.val (t+1)⊆boxAround c T)
    (away:Disjoint (boxAround x.val (t+1)) (boxAround c 1∪{y|latticeDist c y=T})):
    shellArms 2 w x.val s t:=by
  obtain ⟨⟨L,H,sep⟩,closed⟩:=protected_pivot_arms (by omega:2≤t) room away hit miss
  obtain ⟨Q⟩:=closed_pair_bundle closed
  let A:=recut (white_pair_bundle L H sep) (by omega:1<s) st
  let B:=recut Q (by omega:2<s) st
  let C:=annularJoin A B
  refine ⟨{C with colored:=?_}⟩
  have smooth {y:Site}(h:y∈boxAround x.val t)(out:y∉boxAround x.val (s-1)):
      update (kill Z w) x.val false y=w y:=by
    apply low_eq_off Z x w
    · intro e;apply out;rw [e];simp [boxAround,latticeDist_self]
    · exact fun hz=>disjoint_left.mp defectFar h hz
  rintro (i|i) y h
  · have g:=C.colored (Sum.inl i) h
    exact ⟨⟨(smooth g.2 g.1.2).symm.trans g.1.1,g.1.2⟩,g.2⟩
  · have g:=C.colored (Sum.inr i) h
    exact ⟨⟨(smooth g.2 g.1.2).symm.trans g.1.1,g.1.2⟩,g.2⟩

theorem spatial_classification {w:Config}{c:Site}{T:ℕ}(x:Board c T)
    (yes:FourBox (update w x.val true) c T)(no:¬FourBox (update w x.val false) c T):
    ∃Z:Finset (Board c T),Z.card≤1 ∧ x∉Z ∧ (∀y∈Z,w y.val=true) ∧
      ∀s t:ℕ,3≤s→s≤t→boxAround x.val (t+1)⊆boxAround c T→
        Disjoint (boxAround x.val (t+1)) (boxAround c 1∪{y|latticeDist c y=T})→
          (Disjoint (boxAround x.val t) (Subtype.val '' (Z:Set (Board c T)))→shellArms 2 w x.val s t) ∧
          (Subtype.val '' (Z:Set (Board c T))⊆boxAround x.val (s-1)→shellArms 4 w x.val s t):=by
  obtain ⟨Z,card,out,occ,hit,miss⟩:=real_pivot_in_one_defect_field x yes no
  exact ⟨Z,card,out,occ,fun s t s3 st room away=>
    ⟨fun far=>inward_four x Z hit miss far s3 st room away,
     fun near=>outward_six x Z yes hit miss near s3 st room away⟩⟩

#print axioms inward_four
#print axioms spatial_classification
end KiwiLean.R404.Triangular.ArmMenger
/-! Product rule for disjoint finite arm tests on the true Bernoulli lattice. -/
namespace KiwiLean.R404.Triangular.Pivotal
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
noncomputable section
def ReadsSites (U : Set Site) (E : Set Config) : Prop :=
  ∀ a b : Config, (∀ x∈U, a x=b x) → (a∈E ↔ b∈E)

def fillBits (U : Set Site) (a : U → Bool) : Config :=
  fun x => if h : x∈U then a ⟨x,h⟩ else false

theorem ReadsSites.preimage {U : Set Site} {E : Set Config} (h : ReadsSites U E) :
    E = readColors U ⁻¹' {a | fillBits U a∈E} := by
  ext ω
  exact h ω (fillBits U (readColors U ω)) (fun x hx => by simp [fillBits,hx,readColors])

theorem ReadsSites.inter {U V : Set Site} {E F : Set Config}
    (hE : ReadsSites U E) (hF : ReadsSites V F) : ReadsSites (U∪V) (E∩F) := by
  intro a b h
  exact and_congr (hE a b (fun x hx => h x (Or.inl hx)))
    (hF a b (fun x hx => h x (Or.inr hx)))

theorem measureReal_inter_of_reads (p : Set.Icc (0:ℝ) 1) {U V : Set Site} {E F : Set Config}
    (hU : U.Finite) (hV : V.Finite) (off : Disjoint U V) (hE : ReadsSites U E) (hF : ReadsSites V F) :
    (siteLaw p).real (E∩F)=(siteLaw p).real E*(siteLaw p).real F := by
  let : Finite U := hU.to_subtype
  let : Finite V := hV.to_subtype
  have I := iIndepFun.indepFun_set U V off (independent_site_bits p) (fun q => measurable_pi_apply q)
  rw [hE.preimage,hF.preimage]
  simp only [measureReal_def,← ENNReal.toReal_mul]
  apply congrArg ENNReal.toReal
  exact I.meas_inter ⟨_,(Set.to_countable _).measurableSet,rfl⟩
    ⟨_,(Set.to_countable _).measurableSet,rfl⟩

theorem measureReal_inter_three_of_reads (p : Set.Icc (0:ℝ) 1)
    {U V W : Set Site} {E F G : Set Config}
    (hU : U.Finite) (hV : V.Finite) (hW : W.Finite)
    (uv : Disjoint U V) (uw : Disjoint U W) (vw : Disjoint V W)
    (hE : ReadsSites U E) (hF : ReadsSites V F) (hG : ReadsSites W G) :
    (siteLaw p).real ((E∩F)∩G)=(siteLaw p).real E*(siteLaw p).real F*(siteLaw p).real G := by
  have d : Disjoint (U∪V) W := Set.disjoint_left.mpr fun _ h q =>
    h.elim (fun h => Set.disjoint_left.mp uw h q) (fun h => Set.disjoint_left.mp vw h q)
  rw [measureReal_inter_of_reads p (hU.union hV) hW d (hE.inter hF) hG,
    measureReal_inter_of_reads p hU hV uv hE hF]

theorem reads_fourBox (x : Site) (t : ℕ) :
    ReadsSites (boxAround x t) {ω | FourBox ω x t} := by
  have move {ω ν : Config} (same : ∀ q∈boxAround x t, ω q=ν q) :
      FourBox ω x t → FourBox ν x t := by
    rintro ⟨W⟩
    refine ⟨{ W with colored := ?_ }⟩
    rintro (i|i) q hq
    · have h := W.colored (Sum.inl i) hq
      exact ⟨(same q h.2).symm.trans h.1,h.2⟩
    · have h := W.colored (Sum.inr i) hq
      exact ⟨(same q h.2).symm.trans h.1,h.2⟩
  intro ω ν s
  exact ⟨move s,move (fun q h => (s q h).symm)⟩

theorem reads_threeAnnulus (x : Site) (s t : ℕ) :
    ReadsSites (boxAround x t ∩ (boxAround x (s-1))ᶜ) {ω | ThreeAnnulus ω x s t} :=
  fun _ _ h => ⟨annulus_change h,annulus_change (fun q hq => (h q hq).symm)⟩

theorem box_disjoint' {x y : Site} {u t : ℕ} (h : u+t<latticeDist x y) :
    Disjoint (boxAround x u) (boxAround y t) := by
  refine Set.disjoint_left.mpr ?_
  intro z a b
  have bd := latticeDist_triangle x z y
  rw [latticeDist_comm z y] at bd
  have au : latticeDist x z≤u := a
  have bt : latticeDist y z≤t := b
  omega


end
end KiwiLean.R404.Triangular.Pivotal



/-! Product cost of a physical unordered positive four-arm pivot. Only the
scale of its exceptional vertex is summed; no site-count multiplicity. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal MeasureTheory
open scoped Classical ENNReal BigOperators

def phaseEvent (k:ℕ)(x:Site)(s t:ℕ):Set Config:={w|shellArms k w x s t}
def phaseCost (p:Icc (0:ℝ) 1)(k:ℕ)(x:Site)(s t:ℕ):ℝ:=(siteLaw p).real (phaseEvent k x s t)

theorem shell_reads (k:ℕ)(x:Site)(s t:ℕ):
    ReadsSites (boxAround x t∩(boxAround x (s-1))ᶜ) (phaseEvent k x s t):=by
  have move {a b:Config}(h:∀q∈boxAround x t∩(boxAround x (s-1))ᶜ,a q=b q):
      shellArms k a x s t→shellArms k b x s t:=by
    rintro ⟨W⟩
    refine ⟨{W with colored:=?_}⟩
    rintro (i|i) q hq
    · have e:=W.colored (Sum.inl i) hq
      exact ⟨⟨(h q ⟨e.2,e.1.2⟩).symm.trans e.1.1,e.1.2⟩,e.2⟩
    · have e:=W.colored (Sum.inr i) hq
      exact ⟨⟨(h q ⟨e.2,e.1.2⟩).symm.trans e.1.1,e.1.2⟩,e.2⟩
  intro a b same
  exact ⟨move same,move (fun q hq=>(same q hq).symm)⟩

theorem separate_shells (p:Icc (0:ℝ) 1)(x:Site){k l a b s t:ℕ}(gap:b<s):
    (siteLaw p).real (phaseEvent k x a b∩phaseEvent l x s t)=phaseCost p k x a b * phaseCost p l x s t:=by
  apply measureReal_inter_of_reads p ((finite_boxAround x b).subset inter_subset_left) ((finite_boxAround x t).subset inter_subset_left) _ (shell_reads k x a b) (shell_reads l x s t)
  exact disjoint_left.mpr fun y hy hz=>hz.2 ((show latticeDist x y≤b from hy.1).trans (by omega))

def positiveFlag (c:Site)(T:ℕ)(x:Board c T):Set Config:=
  {w|FourBox (update w x.val true) c T ∧ ¬FourBox (update w x.val false) c T}

def shellCap (x:Site)(t a b:ℕ)(J:Finset ℕ)(u v:ℕ→ℕ):Set Config:=
  (phaseEvent 4 x a t∪phaseEvent 2 x 3 b)∪⋃j∈J,(phaseEvent 2 x 3 (u j)∩phaseEvent 4 x (v j) t)

theorem flag_subset_cap {c:Site}{T t:ℕ}(x:Board c T)
    (room:boxAround x.val (t+1)⊆boxAround c T)
    (away:Disjoint (boxAround x.val (t+1)) (boxAround c 1∪{y|latticeDist c y=T}))
    {a b:ℕ}(a3:3≤a)(atop:a≤t)(b3:3≤b)(bt:b≤t)
    (J:Finset ℕ)(u v:ℕ→ℕ)
    (windows:∀j∈J,3≤u j ∧ u j<v j ∧ v j≤t)
    (grid:∀d:ℕ,d≤a-1 ∨ b<d ∨ ∃j∈J,u j<d ∧ d≤v j-1):
    positiveFlag c T x⊆shellCap x.val t a b J u v:=by
  let A:=phaseEvent 4 x.val a t
  let B:=phaseEvent 2 x.val 3 b
  let middle(j:ℕ):=phaseEvent 2 x.val 3 (u j)∩phaseEvent 4 x.val (v j) t
  have cap:positiveFlag c T x⊆(A∪B)∪⋃j∈J,middle j:=by
    intro w h
    obtain ⟨Z,card,_,_,fac⟩:=spatial_classification x h.1 h.2
    have low (s r:ℕ)(s3:3≤s)(sr:s≤r)(rt:r≤t):=
      fac s r s3 sr (fun z hz=>room ((show latticeDist x.val z≤r+1 from hz).trans (by omega)))
        (away.mono_left (fun z hz=>(show latticeDist x.val z≤r+1 from hz).trans (by omega)))
    have near {d:ℕ}(h:∀y∈Z,latticeDist x.val y.val≤d):Subtype.val '' (Z:Set (Board c T))⊆boxAround x.val d:=by
      rintro _ ⟨y,hy,rfl⟩;exact h y hy
    have far {d:ℕ}(h:∀y∈Z,d<latticeDist x.val y.val):Disjoint (boxAround x.val d) (Subtype.val '' (Z:Set (Board c T))):=by
      apply disjoint_left.mpr
      rintro _ inc ⟨y,hy,rfl⟩
      exact (not_le_of_gt (h y hy)) inc
    by_cases empty:Z=∅
    · exact Or.inl (Or.inr ((low 3 b (by decide) b3 bt).1 (far (by simp [empty]))))
    obtain ⟨z,mem⟩:=Finset.nonempty_iff_ne_empty.mpr empty
    have same(y:Board c T)(hy:y∈Z):y=z:=Finset.card_le_one.mp card y hy z mem
    rcases grid (latticeDist x.val z.val) with small|large|⟨j,hj,inr,outr⟩
    · exact Or.inl (Or.inl ((low a t a3 atop le_rfl).2 (near (fun y hy=>by simpa only [same y hy] using small))))
    · exact Or.inl (Or.inr ((low 3 b (by decide) b3 bt).1 (far (fun y hy=>by simpa only [same y hy] using large))))
    · obtain ⟨uj,gap,vt⟩:=windows j hj
      exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,
        ⟨(low 3 (u j) (by decide) uj (gap.le.trans vt)).1 (far (fun y hy=>by simpa only [same y hy] using inr)),
        (low (v j) t (by omega) vt le_rfl).2 (near (fun y hy=>by simpa only [same y hy] using outr))⟩⟩⟩)
  exact cap

theorem cap_cost (p:Icc (0:ℝ) 1)(x:Site) (t a b:ℕ)(J:Finset ℕ)(u v:ℕ→ℕ)(gaps:∀j∈J,u j<v j):
    (siteLaw p).real (shellCap x t a b J u v)≤phaseCost p 4 x a t+phaseCost p 2 x 3 b+
      ∑j∈J,phaseCost p 2 x 3 (u j)*phaseCost p 4 x (v j) t:=by
  let A:=phaseEvent 4 x a t
  let B:=phaseEvent 2 x 3 b
  let middle(j:ℕ):=phaseEvent 2 x 3 (u j)∩phaseEvent 4 x (v j) t
  let μ:=siteLaw p
  apply (measureReal_union_le _ _).trans
  have sum:=measureReal_biUnion_finset_le (μ:=μ) J middle
  apply add_le_add (measureReal_union_le A B) (sum.trans_eq ?_)
  exact Finset.sum_congr rfl fun j hj=>separate_shells p x (gaps j hj)

theorem scale_only_pivot_price {c:Site}{T t:ℕ}(x:Board c T)(p:Icc (0:ℝ) 1)
    (room:boxAround x.val (t+1)⊆boxAround c T)
    (away:Disjoint (boxAround x.val (t+1)) (boxAround c 1∪{y|latticeDist c y=T}))
    {a b:ℕ}(a3:3≤a)(atop:a≤t)(b3:3≤b)(bt:b≤t)
    (J:Finset ℕ)(u v:ℕ→ℕ)
    (windows:∀j∈J,3≤u j ∧ u j<v j ∧ v j≤t)
    (grid:∀d:ℕ,d≤a-1 ∨ b<d ∨ ∃j∈J,u j<d ∧ d≤v j-1):
    (siteLaw p).real (positiveFlag c T x)≤phaseCost p 4 x.val a t+phaseCost p 2 x.val 3 b+
      ∑j∈J,phaseCost p 2 x.val 3 (u j)*phaseCost p 4 x.val (v j) t:=by
  exact (measureReal_mono (flag_subset_cap x room away a3 atop b3 bt J u v windows grid) (measure_ne_top (siteLaw p) _)).trans
    (cap_cost p x.val t a b J u v (fun j hj=>(windows j hj).2.1))

theorem dyadic_partition (J:ℕ):
    4≤2^(J+3) ∧ 3≤2^(J+2)-1 ∧ 2^(J+2)-1≤2^(J+3) ∧
    (∀j∈Finset.Ico 2 (J+2),3≤2^j-1 ∧ 2^j-1<2^(j+1) ∧ 2^(j+1)≤2^(J+3)) ∧
    (∀d:ℕ,d≤4-1 ∨ 2^(J+2)-1<d ∨ ∃j∈Finset.Ico 2 (J+2),2^j-1<d ∧ d≤2^(j+1)-1):=by
  let pow(k:ℕ):ℕ:=2^k
  have mono {k l:ℕ}(kl:k≤l):pow k≤pow l:=Nat.pow_le_pow_right (by decide:(0:ℕ)<2) kl
  have four:4≤pow (J+2):=mono (show 2≤J+2 by omega)
  have upto:pow (J+2)≤pow (J+3):=mono (by omega)
  have lo:3≤2^(J+2)-1:=by change 3≤pow (J+2)-1;omega
  have high:2^(J+2)-1≤2^(J+3):=by change pow (J+2)-1≤pow (J+3);omega
  refine ⟨four.trans upto,lo,high,?_,?_⟩
  · intro j hj
    obtain ⟨lo,hi⟩:=Finset.mem_Ico.mp hj
    have a4:4≤2^j:=mono lo
    exact ⟨by omega,by rw [pow_succ];omega,mono (by omega)⟩
  · intro d
    by_cases low:d≤4-1
    · exact Or.inl low
    by_cases high:pow (J+2)-1<d
    · exact Or.inr (Or.inl high)
    have dp:d≠0:=by omega
    let j:=Nat.log 2 d
    have jl:2≤j:=(Nat.le_log_iff_pow_le (by decide) dp).mpr (by omega)
    have ju:j<J+2:=(Nat.log_lt_iff_lt_pow (by decide) dp).mpr (by change d<pow (J+2);omega)
    have l:2^j≤d:=Nat.pow_log_le_self _ dp
    have r:d<2^(j+1):=Nat.lt_pow_succ_log_self (by decide) _
    exact Or.inr (Or.inr ⟨j,Finset.mem_Ico.mpr ⟨jl,ju⟩,by omega,by omega⟩)

theorem dyadic_pivot_price {c:Site}{T:ℕ}(x:Board c T)(p:Icc (0:ℝ) 1)(J:ℕ)
    (room:boxAround x.val (2^(J+3)+1)⊆boxAround c T)
    (away:Disjoint (boxAround x.val (2^(J+3)+1)) (boxAround c 1∪{y|latticeDist c y=T})):
    (siteLaw p).real (positiveFlag c T x)≤phaseCost p 4 x.val 4 (2^(J+3))+
      phaseCost p 2 x.val 3 (2^(J+2)-1)+
      ∑j∈Finset.Ico 2 (J+2),phaseCost p 2 x.val 3 (2^j-1)*phaseCost p 4 x.val (2^(j+1)) (2^(J+3)):=by
  obtain ⟨up,lower,outer,range,grid⟩:=dyadic_partition J
  exact scale_only_pivot_price x p room away (by decide) up lower outer
      (Finset.Ico 2 (J+2)) (fun j=>2^j-1) (fun j=>2^(j+1)) range grid

#print axioms separate_shells
#print axioms scale_only_pivot_price
#print axioms dyadic_pivot_price
end KiwiLean.R404.Triangular.ArmMenger
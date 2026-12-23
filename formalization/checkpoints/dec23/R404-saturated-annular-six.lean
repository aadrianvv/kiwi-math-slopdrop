import KiwiLean.R404.Dec23PhysicalOneDefect
import KiwiLean.R404.Dec23RetagRoutes
import KiwiLean.R404.Dec23GPSLocalPivotArms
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
/-! The critical minimum cut is completely saturated. For any successful
k disjoint paths, the pivot and its k-1 exceptional sites biject with
these paths; each path visits its own cut vertex and no other one. -/
noncomputable section
namespace KiwiLean.R404.VertexMenger
open Set Function Relation
open scoped Classical

theorem crossing_cut_bijection {V:Type*}{E:V→V→Prop}{A B U:Set V}{v:V}{k:ℕ}
    (Z:Finset V)(small:Z.card<k)
    (miss:¬avoidTrack E A B U Z)
    (P:Fin k→Track (gated E (insert v U)) (A∩insert v U) (B∩insert v U))
    (dis:Pairwise (Disjoint on (fun i=>(P i).used))):
    ∃e:Fin k≃↥(insert v Z),∀i(y:↥(insert v Z)),y.val∈(P i).used ↔ e i=y:=by
  let C:=insert v Z
  have meet(i:Fin k):∃y:↥C,y.val∈(P i).used:=by
    by_contra! h
    have away:(P i).used⊆U:=by
      intro y hy
      rcases used_open (P i) hy with eq|yes
      · exact (h ⟨v,Finset.mem_insert_self _ _⟩ (eq ▸ hy)).elim
      · exact yes
    apply miss
    refine ⟨retag (P i) away,disjoint_left.mpr ?_⟩
    intro y hy hz
    exact h ⟨y,Finset.mem_insert_of_mem hz⟩ hy
  choose f hits using meet
  have inj:Injective f:=by
    intro i j ij
    by_contra ne
    exact disjoint_left.mp (dis ne) (hits i) (by rw [ij];exact hits j)
  have size:Fintype.card (Fin k)=Fintype.card ↥C:=by
    apply le_antisymm (Fintype.card_le_of_injective f inj)
    simp only [Fintype.card_fin,Fintype.card_coe]
    exact (Finset.card_insert_le _ _).trans (by omega)
  let e:=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,size⟩)
  refine ⟨e,?_⟩
  intro i y
  constructor
  · intro yh
    obtain ⟨j,rfl⟩:=e.surjective y
    by_contra diff
    have ij:i≠j:=fun eq=>diff (congrArg e eq)
    exact disjoint_left.mp (dis ij) yh (hits j)
  · rintro rfl;exact hits i

theorem exact_pivot_separator {V:Type*}[Fintype V]{E:V→V→Prop}{A B U:Set V}{v:V}{k:ℕ}
    (out:v∉U)(yes:Packs k (gated E (insert v U)) (A∩insert v U) (B∩insert v U))
    (no:¬Packs k (gated E U) (A∩U) (B∩U)):
    ∃Z:Finset V,Z.card+1=k ∧ (Z:Set V)⊆U ∧ avoidTrack E A B (insert v U) Z ∧
       ¬avoidTrack E A B U Z ∧
       ∀(P:Fin k→Track (gated E (insert v U)) (A∩insert v U) (B∩insert v U)),
         Pairwise (Disjoint on (fun i=>(P i).used)) →
         ∃e:Fin k≃↥(insert v Z),∀i(y:↥(insert v Z)),y.val∈(P i).used ↔ e i=y:=by
  obtain ⟨Z,small,sub,hit,miss⟩:=single_site_pivot_after_deleting yes no
  have ex:=crossing_cut_bijection (v:=v) Z small miss
  obtain ⟨P,dis⟩:=yes
  obtain ⟨e,_⟩:=ex P dis
  have card:=Fintype.card_congr e
  have vz:v∉Z:=fun hz=>out (sub hz)
  simp only [Fintype.card_fin,Fintype.card_coe,Finset.card_insert_of_notMem vz] at card
  exact ⟨Z,card.symm,sub,hit,miss,ex⟩

#print axioms crossing_cut_bijection
#print axioms exact_pivot_separator
end KiwiLean.R404.VertexMenger


/-! Unordered k-white/two-black *annuli*, not just boxes. Every actual
white-direction site pivotal is ordinary one-color pivotal after exactly
k-1 exceptional occupied vertices are suppressed. The shell's true hole
is kept closed independently, so the resulting ordinary connectivity
test uses the actual annular domain. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Relation VertexMenger Pivotal GPSLocal
open scoped Classical

def zoneGate (H:Set Site)(w:Config):Config:=fun y=>if y∈H then w y else false

theorem open_seal (H:Set Site)(w:Config):openSites (zoneGate H w)=openSites w∩H:=by
  ext y
  by_cases h:y∈H <;> simp [zoneGate,openSites,h]

theorem seal_update {H:Set Site}{z:Site}(h:z∈H)(w:Config)(b:Bool):
    zoneGate H (update w z b)=update (zoneGate H w) z b:=by
  funext y
  by_cases eq:y=z
  · subst y;simp [zoneGate,h]
  · simp only [zoneGate,Function.update_of_ne eq]

theorem seal_kill {c:Site}{t:ℕ}(H:Set Site)(Z:Finset (Board c t))(w:Config):
    kill Z (zoneGate H w)=zoneGate H (kill Z w):=by
  funext y
  by_cases h:y∈H <;> by_cases z:y∈Subtype.val '' (Z:Set (Board c t)) <;> simp [kill,zoneGate,h,z]

theorem sealed_connects {D H A B:Set Site}{w:Config}:connects D A B (zoneGate H w) ↔ connects (D∩H) A B w:=by
  unfold connects
  rw [open_seal]
  have order:(openSites w∩H)∩D=openSites w∩(D∩H):=by ext y;exact ⟨fun h=>⟨h.1.1,h.2,h.1.2⟩,fun h=>⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩
  rw [order]

def bundleSelect {κ ι:Type*}{color:κ→Set Site}{c:Site}{r t:ℕ}
    (W:ColorArmBundle κ color c r t)(f:ι→κ)(inj:Injective f):
    ColorArmBundle ι (fun i=>color (f i)) c r t:=
  ⟨W.region ∘ f,W.source ∘ f,W.target ∘ f,fun _ _ ne=>W.disjoint (fun e=>ne (inj e)),
      fun i=>W.colored (f i),fun i=>W.starts (f i),fun i=>W.ends (f i),fun i=>W.walk (f i)⟩

theorem shell_iff_routes {k r t:ℕ}{c:Site}{w:Config}:
    shellArms k w c r t ↔ routes k c r t (openSites w∩(boxAround c (r-1))ᶜ) ∧
       Nonempty (ColorArmBundle (Fin 2) (fun _=>{z|w z=false} ∩ (boxAround c (r-1))ᶜ) c r t):=by
  constructor
  · rintro ⟨W⟩
    exact ⟨routes_of_bundle (bundleSelect W Sum.inl Sum.inl_injective),⟨bundleSelect W Sum.inr Sum.inr_injective⟩⟩
  · rintro ⟨p,⟨B⟩⟩
    exact ⟨annularJoin (bundle_of_routes p).some B⟩

theorem annular_pivot_exact_defects {k r T:ℕ}{c:Site}{w:Config}(x:Board c T)
    (yes:shellArms k (update w x.val true) c r T)(no:¬shellArms k (update w x.val false) c r T):
    x.val∉boxAround c (r-1) ∧ ∃Z:Finset (Board c T),Z.card+1=k ∧ x∉Z ∧
       (∀z∈Z,z.val∉boxAround c (r-1) ∧ w z.val=true) ∧
       connects (boxAround c T∩(boxAround c (r-1))ᶜ) (boxAround c r) {y|latticeDist c y=T}
         (update (kill Z w) x.val true) ∧
       ¬connects (boxAround c T∩(boxAround c (r-1))ᶜ) (boxAround c r) {y|latticeDist c y=T}
         (update (kill Z w) x.val false):=by
  let _:Fintype (Board c T):=(finite_boxAround c T).fintype
  let H:=(boxAround c (r-1))ᶜ
  obtain ⟨white,⟨black⟩⟩:=shell_iff_routes.mp yes
  have blackOff:Nonempty (ColorArmBundle (Fin 2) (fun _=>{z|update w x.val false z=false}∩H) c r T):=by
    refine ⟨{black with colored:=?_}⟩
    intro i y hy
    have e:=black.colored i hy
    refine ⟨⟨?_,e.1.2⟩,e.2⟩
    by_cases q:y=x.val
    · subst y;simp
    · simpa only [mem_ofPred_eq,Function.update_of_ne q] using e.1.1
  have whiteOff:¬routes k c r T (openSites (update w x.val false)∩H):=
    fun W=>no (shell_iff_routes.mpr ⟨W,blackOff⟩)
  have xH:x.val∈H:=by
    by_contra absent
    have same:openSites (update w x.val true)∩H=openSites (update w x.val false)∩H:=by
      ext y
      by_cases q:y=x.val
      · subst y;simp [absent]
      · simp [openSites,Function.update_of_ne q]
    exact whiteOff (same ▸ white)
  let v:=zoneGate H w
  have normalize(b:Bool):openSites (update w x.val b)∩H=openSites (update v x.val b):=by
    rw [←open_seal,seal_update xH]
  rw [normalize true] at white
  rw [normalize false] at whiteOff
  let U:=usable c T (openSites (update v x.val false))
  have vu:x∉U:=by simp [U,usable,openSites]
  have up:usable c T (openSites (update v x.val true))=insert x U:=by
    ext z;by_cases eq:z=x
    · subst z;simp [usable,openSites]
    · have diff:z.val≠x.val:=fun e=>eq (Subtype.ext e)
      simp [usable,U,openSites,eq,Function.update_of_ne diff]
  unfold routes at white whiteOff
  rw [up] at white
  obtain ⟨Z,card,sub,hit,miss,_⟩:=exact_pivot_separator vu white whiteOff
  have out:x∉Z:=fun hz=>vu (sub hz)
  have actual(z:Board c T)(hz:z∈Z):z.val∉boxAround c (r-1) ∧ w z.val=true:=by
    have ne:z.val≠x.val:=fun eq=>out ((Subtype.ext eq:z=x) ▸ hz)
    have h:zoneGate H w z.val=true:=by
      simpa only [U,usable,v,openSites,mem_ofPred_eq,Function.update_of_ne ne] using sub hz
    by_cases ok:z.val∈H
    · exact ⟨ok,by simpa only [zoneGate,ite_eq_left ok] using h⟩
    · simp [zoneGate,ok] at h
  have liftTest (b:Bool):avoidTrack edges (inner c r T) (outer c T)
       (usable c T (openSites (update v x.val b))) Z ↔
       connects (boxAround c T∩H) (boxAround c r) {y|latticeDist c y=T} (update (kill Z w) x.val b):=by
    rw [avoid_iff_masked_connects,commute_kill out]
    change connects _ _ _ (update (kill Z (zoneGate H w)) x.val b) ↔ _
    rw [seal_kill,←seal_update xH,sealed_connects]
  rw [←up] at hit
  exact ⟨xH,Z,card,out,actual,(liftTest true).mp hit,fun h=>miss ((liftTest false).mpr h)⟩

#print axioms shell_iff_routes
#print axioms annular_pivot_exact_defects
end KiwiLean.R404.Triangular.ArmMenger

/-! An arbitrary successful simple realization must hit the pivot cut
exactly once per arm, with different cut vertices on different arms.
We retain this for the actual simple lattice walks to avoid overcounting
the choices of a deleting set or its position. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal
open scoped Classical

theorem region_match {V:Type*}{k:ℕ}(C:Finset V)(S:Fin k→Set V)(dis:Pairwise (Disjoint on S))
    (meet:∀i,∃y:↥C,y.val∈S i)(small:C.card≤k):
    ∃e:Fin k≃↥C,∀i(y:↥C),y.val∈S i ↔ e i=y:=by
  choose h good using meet
  have inj:Injective h:=by
    intro i j eq
    by_contra diff
    exact disjoint_left.mp (dis diff) (good i) (by rw [eq];exact good j)
  have size:Fintype.card (Fin k)=Fintype.card ↥C:=by
    apply le_antisymm (Fintype.card_le_of_injective h inj)
    simpa only [Fintype.card_fin,Fintype.card_coe] using small
  let e:=Equiv.ofBijective h ((Fintype.bijective_iff_injective_and_card h).mpr ⟨inj,size⟩)
  refine ⟨e,?_⟩
  intro i y
  constructor
  · intro yh
    obtain ⟨j,rfl⟩:=e.surjective y
    by_contra diff
    exact disjoint_left.mp (dis (fun eq=>diff (congrArg e eq))) yh (good j)
  · rintro rfl;exact good i

def contacts {c:Site}{T:ℕ}(x:Board c T)(Z:Finset (Board c T)):Finset Site:=
  insert x.val (Z.image Subtype.val)

theorem simple_route_contacts {w:Config}{c:Site}{k r T:ℕ}(x:Board c T)(Z:Finset (Board c T))
    (count:Z.card+1=k)
    (miss:¬connects (boxAround c T∩(boxAround c (r-1))ᶜ) (boxAround c r) {y|latticeDist c y=T}
      (update (kill Z w) x.val false))
    (O:ColorArmBundle (Fin k) (fun _=>openSites (update w x.val true)∩(boxAround c (r-1))ᶜ) c r T)
    (P:∀i,latticeWalkGraph.Walk (O.source i) (O.target i))
    (cover:∀i v,v∈(P i).support→v∈O.region i):
    ∃e:Fin k≃↥(contacts x Z),∀i(y:↥(contacts x Z)),y.val∈(P i).support ↔ e i=y:=by
  let C:=contacts x Z
  let S(i:Fin k):Set Site:={v|v∈(P i).support}
  have dis:Pairwise (Disjoint on S):=fun _ _ ne=>(O.disjoint ne).mono (cover _) (cover _)
  have size:C.card≤k:=(Finset.card_insert_le _ _).trans (by have b:=Finset.card_image_le (s:=Z) (f:=Subtype.val);omega)
  apply region_match C S dis _ size
  intro i
  by_contra! no
  apply miss
  refine ⟨O.source i,O.starts i,O.target i,O.ends i,?_⟩
  have actual(z:Site)(hz:z∈(P i).support):z∈openSites (update (kill Z w) x.val false)∩
      (boxAround c T∩(boxAround c (r-1))ᶜ):=by
    have off:z∉C:=fun h=>no ⟨z,h⟩ hz
    have ne:z≠x.val:=fun e=>off (e ▸ Finset.mem_insert_self _ _)
    have nz:z∉Subtype.val '' (Z:Set (Board c T)):=by
      rintro ⟨a,ma,rfl⟩
      exact off (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,ma,rfl⟩))
    obtain ⟨⟨white,hole⟩,board⟩:=O.colored i (cover i z hz)
    refine ⟨?_,board,hole⟩
    change update (kill Z w) x.val false z=true
    rw [low_eq_off Z x w ne nz]
    simpa only [openSites,mem_ofPred_eq,Function.update_of_ne ne] using white
  have lifted:Walk (openSites (update (kill Z w) x.val false)∩(boxAround c T∩(boxAround c (r-1))ᶜ))
      ((P i).getVert 0) ((P i).getVert (P i).length):=by
    apply (walk_interval (P i) (Nat.zero_le _) le_rfl).mono
    rintro z ⟨j,_,rfl⟩
    exact actual _ ((P i).getVert_mem_support j)
  simpa only [SimpleGraph.Walk.getVert_zero,SimpleGraph.Walk.getVert_length] using lifted

#print axioms region_match
#print axioms simple_route_contacts
end KiwiLean.R404.Triangular.ArmMenger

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
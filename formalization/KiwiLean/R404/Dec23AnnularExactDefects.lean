import KiwiLean.R404.Dec23DefectOuterSix
import KiwiLean.R404.Dec23ExactPivotCut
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
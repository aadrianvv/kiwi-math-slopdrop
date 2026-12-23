import KiwiLean.R404.Dec23PhysicalOneDefect
import KiwiLean.R404.Dec23RetagRoutes
import KiwiLean.R404.Dec23GPSPhysicalClockArms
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


theorem real_alternating_arms_after_one_defect {w:Config}{c:Site}{t s:ℕ}(x:Board c t)
    (yes:FourBox (update w x.val true) c t)(no:¬FourBox (update w x.val false) c t)
    (s2:2≤s)(room:boxAround x.val (s+1)⊆boxAround c t)
    (away:Disjoint (boxAround x.val (s+1)) (boxAround c 1∪{y|latticeDist c y=t})):
    ∃Z:Finset (Board c t),Z.card≤1 ∧ x∉Z ∧ (∀y∈Z,w y.val=true) ∧ physicalArms x.val s (kill Z w):=by
  obtain ⟨Z,zl,out,actual,pos,neg⟩:=real_pivot_in_one_defect_field x yes no
  exact ⟨Z,zl,out,actual,physical_pivot s2 room away pos neg⟩

#print axioms real_alternating_arms_after_one_defect

#print axioms real_pivot_in_one_defect_field
#print axioms two_pairs_force_local_arms_with_one_defect
end KiwiLean.R404.Triangular.ArmMenger
import KiwiLean.R404.Dec23GPSArmSeparation
import KiwiLean.R404.Dec23GPSLocalImportant

/-! A pivotal point of the *alternating four-arm* event is itself locally a
four-arm point. Global disjointness of a repaired ray is not assumed: any local
bypass stays in its old monochromatic component, disjoint from the other ray of
that color by the two-spoke winding theorem. Thus a real single-color terminal
connection actually fails, and the same protected four-ray theorem applies. -/
noncomputable section
open Real Set Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSLocal

def patchSites (t : ℕ) (u : Config) (c : Bool) : Set Site :=
  {z | z∈boxAround 0 t ∧ z≠0 ∧ u z=c}
def wire (t : ℕ) (u : Config) (c : Bool) (start : Site) : Prop :=
  ∃y,latticeDist 0 y=t ∧ Walk (patchSites t u c) start y

theorem at_origin (t : ℕ) (w : Config) :
    physicalArms 0 t w ↔ ∃A : Clock.Threads w {z|latticeDist 0 z=t},∀n,A.region n⊆boxAround 0 t := by
  let P (v : Config) := ∃ A : Clock.Threads v {z | latticeDist 0 z=t},∀n,A.region n⊆boxAround 0 t
  exact (congrArg P (show shiftConfig 0 w=w by funext z;simp [shiftConfig])).to_iff

theorem essential_wire {t : ℕ} {u v : Config} {j : Site} (changed : u j≠v j)
    (same : ∀k,k≠j→u k=v k) (yes : physicalArms 0 t u) (no : ¬physicalArms 0 t v) :
    ∃d : Fin 6, wire t u (u j) (Clock.neighbor d) ∧ ¬wire t v (u j) (Clock.neighbor d) := by
  obtain ⟨A,loc⟩:=(at_origin t u).mp yes
  let seed (n : Fin 4) := Clock.neighbor (A.direction n)
  let c (n : Fin 4) := Clock.parityColor A.first n
  have good (n : Fin 4) : A.region n⊆patchSites t u (c n) := fun z hz => ⟨loc n hz,A.colored n z hz⟩
  have used : ∃n,j∈A.region n := by
    by_contra! h
    apply no
    apply (at_origin t v).mpr
    refine ⟨{A with colored := ?_},loc⟩
    intro n z hz
    exact ⟨(A.colored n z hz).1,(same z (fun e => h n (e ▸ hz))).symm.trans (A.colored n z hz).2⟩
  obtain ⟨n,hit⟩:=used
  have jc : u j=c n := (A.colored n j hit).2
  rw [jc]
  have orig (m : Fin 4) : wire t u (c m) (seed m) := by
    obtain ⟨y,far,W⟩:=A.reaches m;exact ⟨y,far,W.mono (good m)⟩
  refine ⟨A.direction n,orig n,fun bypass => no ((at_origin t v).mpr ?_)⟩
  let V (m : Fin 4) := if m=n then patchSites t v (c m) else A.region m
  let P (m : Fin 4) := {z | Walk (V m) (seed m) z}
  have before (m : Fin 4) : V m⊆patchSites t u (c m) := by
    by_cases eq : m=n
    · subst m;simp only [V,ite_eq_left rfl]
      rintro z ⟨inside,nz,col⟩
      have off : z≠j := fun e => changed (jc.trans (e ▸ col).symm)
      exact ⟨inside,nz,(same z off).trans col⟩
    · simpa only [V,ite_eq_right eq] using good m
  have after (m : Fin 4) : V m⊆patchSites t v (c m) := by
    by_cases eq : m=n
    · simp [V,eq]
    · simp only [V,ite_eq_right eq];intro z hz
      have off : z≠j := fun e => disjoint_left.mp (A.disjoint eq) (e ▸ hz) hit
      obtain ⟨y,nz,col⟩:=good m hz
      exact ⟨y,nz,(same z off).symm.trans col⟩
  refine ⟨⟨A.direction,A.ordered,A.first,P,?_,fun m z hz => (after m (Walk.target_mem hz)).2,?_⟩,
    fun m z hz => (after m (Walk.target_mem hz)).1⟩
  · intro l m lm
    refine disjoint_left.mpr fun z yl ym => ?_
    have a : Walk (patchSites t u (c l)) (seed l) z := yl.mono (before l)
    have b : Walk (patchSites t u (c m)) (seed m) z := ym.mono (before m)
    have e : c l=c m := a.target_mem.2.2.symm.trans b.target_mem.2.2
    exact opposite_clusters A lm e (a.trans (e ▸ b.symm))
  · intro m
    by_cases e : m=n
    · subst m
      obtain ⟨y,fy,W⟩:=bypass
      have U : Walk (V n) (seed n) y := by simpa only [V,ite_eq_left rfl] using W
      exact ⟨y,fy,(U.restrict_of_component (V:=P n) (fun _ hz => hz)).mono inter_subset_right⟩
    · obtain ⟨y,fy,W⟩:=A.reaches m
      have U : Walk (V m) (seed m) y := by simpa only [V,ite_eq_right e] using W
      exact ⟨y,fy,(U.restrict_of_component (V:=P m) (fun _ hz => hz)).mono inter_subset_right⟩

def colorView (u : Config) (c : Bool) : Config := fun x => decide (u x=c)

theorem wire_eq (t : ℕ) (u : Config) (c : Bool) (a : Site) :
    wire t u c a ↔ connects (boxAround 0 t \ {0}) {a} {z | latticeDist 0 z=t} (colorView u c) := by
  have e : openSites (colorView u c)∩(boxAround 0 t \ {0})=patchSites t u c := by
    ext z;simp only [mem_inter_iff,openSites,colorView,decide_eq_true_eq,patchSites,mem_ofPred_eq,mem_sdiff,mem_singleton_iff];tauto
  unfold connects
  simp only [mem_singleton_iff,exists_eq_left,e]
  rfl

theorem arms_of_view {j : Site} {s : ℕ} {v : Config} (c : Bool) :
    physicalArms j s (colorView v c) → physicalArms j s v := by
  rintro ⟨A,loc⟩
  let origin := if c then A.first else !A.first
  refine ⟨{A with first:=origin,colored:=?_},loc⟩
  intro n z hz
  obtain ⟨ne,clr⟩:=A.colored n z hz
  change decide (v (j+z)=c)=Clock.parityColor A.first n at clr
  refine ⟨ne,?_⟩
  change v (j+z)=Clock.parityColor origin n
  cases c <;> cases f : A.first <;> cases val : v (j+z) <;> fin_cases n <;>
    simp_all [origin,Clock.parityColor]

/-- At every other point away from the three local barriers (hole, starts,
outer shell), the genuine arm-event discrepancy forces a genuine new set of
alternating arms at that point. -/
theorem second_pivot {j : Site} {s t : ℕ} (size : 2≤s)
    (room : boxAround j (s+1)⊆boxAround 0 t \ {0})
    (safe : ∀d:Fin 6, Disjoint (boxAround j (s+1)) ({Clock.neighbor d}∪{z | latticeDist 0 z=t}))
    {u v : Config} (diff : u j≠v j) (off : ∀k,k≠j→u k=v k)
    (yes : physicalArms 0 t u) (no : ¬physicalArms 0 t v) :
    physicalArms j s v := by
  obtain ⟨d,high,low⟩:=essential_wire diff off yes no
  let c:=u j
  let base:=colorView v c
  have H : Function.update base j true=colorView u c := by
    funext z;by_cases e : z=j
    · subst z;simp [colorView,c]
    · simp [base,colorView,Function.update_of_ne e,off z e]
  have L : Function.update base j false=colorView v c := by
    funext z;by_cases e : z=j
    · subst z;simp [colorView,c,diff.symm]
    · simp [base,Function.update_of_ne e]
  apply arms_of_view c
  apply physical_pivot (w:=base) size room (safe d)
  · rw [H];exact (wire_eq _ _ _ _).mp high
  · rw [L];exact fun h => low ((wire_eq _ _ _ _).mpr h)

#print axioms essential_wire
#print axioms second_pivot
end KiwiLean.R404.Triangular.GPSLocal

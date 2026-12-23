import KiwiLean.R404.Dec23GPSFifthChannel

/-! No-five-arm annuli at a genuine four-arm pivotal. Every
macroscopic monochromatic annular channel belongs to exactly one of
the four central sectors, and distinct same-colored sectors remain
disconnected in the *whole punctured ball*. This also treats paths
which may enter and leave an inactive mesoscopic hole: such paths
between exterior tips can be rerouted entirely outside the hole. -/
noncomputable section
open Real Set Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSLocal

def shellSites (r t : ℕ) (u : Config) (c : Bool) := patchSites t u c \ boxAround 0 r

structure Passage (u : Config) (r t : ℕ) (c : Bool) where
  entry:Site
  tip:Site
  near:latticeDist 0 entry=r+1
  far:latticeDist 0 tip=t
  trace:Walk (shellSites r t u c) entry tip

structure Fan {u : Config} (r t : ℕ) (A : Clock.Threads u {z|latticeDist 0 z=t}) where
  port:(n:Fin 4)→Passage u r t (Clock.parityColor A.first n)
  rooted:∀n,Walk (patchSites t u (Clock.parityColor A.first n)) (Clock.neighbor (A.direction n)) (port n).entry

theorem make_fan {u:Config} {r t:ℕ} (size:r+1<t)
    (A:Clock.Threads u {z|latticeDist 0 z=t}) (loc:∀n,A.region n⊆boxAround 0 t) : Nonempty (Fan r t A) := by
  let c (n:Fin 4):=Clock.parityColor A.first n
  let root (n:Fin 4):=Clock.neighbor (A.direction n)
  have f (n:Fin 4) : ∃P:Passage u r t (c n),Walk (patchSites t u (c n)) (root n) P.entry := by
    obtain ⟨y,far,W⟩:=A.reaches n
    have fit : A.region n⊆patchSites t u (c n) := fun z h=>⟨loc n h,A.colored n z h⟩
    -- Reverse first exit from the exterior of B_(r+1) is the last
    -- outward visit of the original path to its (r+1)-layer.
    let S:={z:Site|r+1<latticeDist 0 z}
    have start:latticeDist 0 (root n)≤r+1 := (adjacent_latticeDist_le_one (Clock.neighbor_adjacent _)).trans (by omega)
    have out : y∈S := by change latticeDist 0 y=t at far;change r+1<latticeDist 0 y;omega
    rcases W.symm.stay_or_first_exit (D:=S) out with full|⟨v,x,P,edge,reg,inside⟩
    · exact (start.not_gt (show r+1<latticeDist 0 (root n) from full.target_mem.2)).elim
    · have h1 : r+1<latticeDist 0 v:=P.target_mem.2
      have h2 : latticeDist 0 x≤r+1:=le_of_not_gt inside
      have bound:=(latticeDist_triangle 0 x v).trans
        (Nat.add_le_add (le_refl _) (adjacent_latticeDist_le_one (adjacent_symm edge)))
      have eq:latticeDist 0 x=r+1:=by omega
      have sub : A.region n∩S⊆shellSites r t u (c n):=fun z hz=>⟨fit hz.1,
        fun mem=>(show r+1<latticeDist 0 z from hz.2).not_ge ((show latticeDist 0 z≤r from mem).trans (by omega))⟩
      have back:=((P.mono sub).tail edge ⟨fit reg,fun mem=>by have := (show latticeDist 0 x≤r from mem);omega⟩).symm
      refine ⟨⟨x,y,eq,far,back⟩,(W.mono fit).trans (back.mono sdiff_subset).symm⟩
  choose p h using f
  exact ⟨p,h⟩

namespace Fan
variable {u:Config} {r t:ℕ} {A:Clock.Threads u {z|latticeDist 0 z=t}} (F:Fan r t A)
abbrev c (A:Clock.Threads u {z|latticeDist 0 z=t}) (n:Fin 4) := Clock.parityColor A.first n
def cluster (n:Fin 4):Set Site:={z|Walk (shellSites r t u (c A n)) (F.port n).entry z}

theorem disjoint_clusters : Pairwise (Disjoint on F.cluster) := by
  intro n m ne
  refine disjoint_left.mpr fun z hn hm=>?_
  have X : Walk (patchSites t u (c A n)) (Clock.neighbor (A.direction n)) z :=
    (F.rooted n).trans ((show Walk _ _ _ from hn).mono sdiff_subset)
  have Y : Walk (patchSites t u (c A m)) (Clock.neighbor (A.direction m)) z :=
    (F.rooted m).trans ((show Walk _ _ _ from hm).mono sdiff_subset)
  have same : c A n=c A m := X.target_mem.2.2.symm.trans Y.target_mem.2.2
  exact opposite_clusters A ne same (X.trans (same ▸ Y.symm))

theorem all_channels {b:Bool} (P:Passage u r t b) (sep:(r+1)+1<t)
    (sealed : ¬∃w:Nolin.MixedWord 5,u∈Nolin.relaxedEvent w (r+1) t) :
    ∃n:Fin 4,b=c A n ∧ Walk (shellSites r t u b) P.entry (F.port n).entry := by
  by_contra absent
  let I:=Option (Fin 4)
  let colors : I→Bool := fun n=>n.elim b (c A)
  let en : I→Site := fun n=>n.elim P.entry (fun j=>(F.port j).entry)
  let goal : I→Site := fun n=>n.elim P.tip (fun j=>(F.port j).tip)
  let V (n:I):Set Site:={z|Walk (shellSites r t u (colors n)) (en n) z}
  let col (n:I):Set Site:={z|u z=colors n}
  have fit (n:I): V n ⊆ col n∩boxAround 0 t := by
    intro z h;have sub: z∈patchSites t u (colors n) := (Walk.target_mem h).1;exact ⟨sub.2.2,sub.1⟩
  have another (n:Fin 4) : Disjoint (V .none) (V (.some n)) := by
    refine disjoint_left.mpr fun z h k=>?_
    have X : Walk (shellSites r t u b) P.entry z:=h
    have Y : Walk (shellSites r t u (c A n)) (F.port n).entry z:=k
    have same : b=c A n:=X.target_mem.1.2.2.symm.trans Y.target_mem.1.2.2
    exact absent ⟨n,same,X.trans (same ▸ Y.symm)⟩
  have dis : Pairwise (Disjoint on V) := by
    rintro (a|a) (b|b) ne
    · exact (ne rfl).elim
    · exact another b
    · exact (another a).symm
    · exact F.disjoint_clusters (fun e=>ne (congrArg some e))
  have paths (n:I):Walk (shellSites r t u (colors n)) (en n) (goal n):=by
    cases n with
    | none => exact P.trace
    | some j => exact (F.port j).trace
  have W:ColorArmBundle I col 0 (r+1) t:={
    region:=V,source:=en,target:=goal,disjoint:=dis,colored:=fit
    starts:=fun n=>by cases n with
      |none=>exact P.near.le
      |some j=>exact (F.port j).near.le
    ends:=fun n=>by cases n with
      |none=>exact P.far
      |some j=>exact (F.port j).far
    walk:=fun n=>((paths n).restrict_of_component (V:=V n) (fun _ h=>h)).mono inter_subset_right }
  have two(v:Bool):∃n,colors n=v:=by
    by_cases h:A.first=v
    · exact ⟨some 0,h⟩
    · refine ⟨some 1,?_⟩;change (!A.first)=v;cases e:A.first <;> cases v <;> simp_all
  obtain ⟨w,hit⟩:=Nolin.relaxed_of_bundle (finSuccEquiv 4) sep col W colors (two _) (two _) (fun _ _ h=>h)
  exact sealed ⟨w,by simpa only [show shiftConfig 0 u=u by funext z;simp [shiftConfig]] using hit⟩

/-- Two external tips joined through the punctured ball can be joined
outside its entire inner box; otherwise they would visit both disconnected
same-color central sectors of the alternating four arms. -/
include F in
theorem annular_detour {b:Bool} (P Q:Passage u r t b) (sep:(r+1)+1<t)
    (sealed : ¬∃w:Nolin.MixedWord 5,u∈Nolin.relaxedEvent w (r+1) t)
    (join:Walk (patchSites t u b) P.tip Q.tip) :
    Walk (shellSites r t u b) P.tip Q.tip := by
  obtain ⟨n,cn,N⟩:=F.all_channels P sep sealed
  obtain ⟨m,cm,M⟩:=F.all_channels Q sep sealed
  have id:n=m := by
    by_contra ne
    have A1 : Walk (patchSites t u b) (Clock.neighbor (A.direction n)) P.tip :=
      (cn ▸ F.rooted n).trans ((N.symm.trans P.trace).mono sdiff_subset)
    have A2 : Walk (patchSites t u b) (Clock.neighbor (A.direction m)) Q.tip :=
      (cm ▸ F.rooted m).trans ((M.symm.trans Q.trace).mono sdiff_subset)
    exact opposite_clusters A ne (cn.symm.trans cm) (cn ▸ (A1.trans (join.trans A2.symm)))
  subst m
  exact P.trace.symm.trans (N.trans (M.symm.trans Q.trace))

#print axioms all_channels
#print axioms annular_detour
end Fan
end KiwiLean.R404.Triangular.GPSLocal

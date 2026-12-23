import KiwiLean.R404.Dec23GPSFourFanGeometry
import KiwiLean.R404.Dec23NolinRelaxedBoundary

/-! Every crossing of the annulus belongs to an honest rooted sector in the absence of a fifth arm. -/
noncomputable section
open Real Set Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSLocal.Fan
variable {u:Config} {r t:ℕ} {A:Clock.Threads u {z|latticeDist 0 z=t}} (F:Fan r t A)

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

include F in
/-- Two external tips joined through the punctured ball can be joined
outside its entire inner box; otherwise they would visit both disconnected
same-color central sectors of the alternating four arms. -/
theorem annular_detour {b:Bool} (P Q:Passage u r t b) (sep:(r+1)+1<t)
    (sealed : ¬∃w:Nolin.MixedWord 5,u∈Nolin.relaxedEvent w (r+1) t)
    (join:Walk (patchSites t u b) P.tip Q.tip) :
    Walk (shellSites r t u b) P.tip Q.tip := by
  obtain ⟨n,cn,N⟩:=F.all_channels P sep sealed
  obtain ⟨m,cm,M⟩:=F.all_channels Q sep sealed
  have id:n=m := by
    by_contra ne
    have A1 : Walk (patchSites t u b) (Clock.neighbor (A.direction n)) P.tip :=
      (show Walk (patchSites t u b) _ _ by rw [cn]; exact F.rooted n).trans ((N.symm.trans P.trace).mono sdiff_subset)
    have A2 : Walk (patchSites t u b) (Clock.neighbor (A.direction m)) Q.tip :=
      (show Walk (patchSites t u b) _ _ by rw [cm]; exact F.rooted m).trans ((M.symm.trans Q.trace).mono sdiff_subset)
    exact opposite_clusters A ne (cn.symm.trans cm) (by change Walk (patchSites t u (c A n)) _ _; rw [←cn]; exact A1.trans (join.trans A2.symm))
  subst m
  exact P.trace.symm.trans (N.trans (M.symm.trans Q.trace))

#print axioms all_channels
#print axioms annular_detour
end KiwiLean.R404.Triangular.GPSLocal.Fan

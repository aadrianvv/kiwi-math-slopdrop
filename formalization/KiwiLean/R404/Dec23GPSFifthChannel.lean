import KiwiLean.R404.Dec23GPSSecondPivot
import KiwiLean.R404.Dec23NolinRelaxedBoundary

/-! A detached mesoscopic channel at an actual marked four-arm point
forces a fifth *disjoint* ordinary monochromatic arm. This is local to
the punctured box on the original critical field. An independence or
conditional separation assumption about the retained point is not used. -/
noncomputable section
open Real Set Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSLocal

structure Detached (u : Config) (r t : ℕ) where
  col:Bool
  seed:Site
  tip:Site
  inner:seed∈boxAround 0 r
  far:latticeDist 0 tip=t
  span:Walk (patchSites t u col) seed tip
  missed:∀d:Fin 6,¬Walk (patchSites t u col) (Clock.neighbor d) seed

theorem detached_to_five {u : Config} {r t : ℕ} (one : 1≤r) (sep : r+1<t)
    (four : physicalArms 0 t u) (D : Detached u r t) :
    ∃σ:Nolin.MixedWord 5,u∈Nolin.relaxedEvent σ r t := by
  obtain ⟨A,loc⟩:=(at_origin t u).mp four
  choose y fy W using A.reaches
  let I:=Option (Fin 4)
  let c : I→Bool := fun n=>n.elim D.col (Clock.parityColor A.first)
  let x : I→Site := fun n=>n.elim D.seed (fun l=>Clock.neighbor (A.direction l))
  let z : I→Site := fun n=>n.elim D.tip y
  let src : I→Set Site := fun n=>n.elim (patchSites t u D.col) A.region
  let V (n : I) := {v|Walk (src n) (x n) v}
  let col (n : I) := {v:Site|u v=c n}
  have before (n : I) : src n ⊆ patchSites t u (c n) := by
    cases n with
    | none => exact subset_rfl
    | some l => exact fun v hv=>⟨loc l hv,A.colored l v hv⟩
  have within (n : I) : V n⊆col n∩boxAround 0 t := by
    intro v hv;have h:=before n (Walk.target_mem hv);exact ⟨h.2.2,h.1⟩
  have notMeet (l : Fin 4) : Disjoint (V (.some l)) (V .none) := by
    refine disjoint_left.mpr fun v ha hb=>?_
    have a : Walk (patchSites t u (Clock.parityColor A.first l)) (Clock.neighbor (A.direction l)) v :=
      Walk.mono (before (.some l)) ha
    have b : Walk (patchSites t u D.col) D.seed v := hb
    have eq:Clock.parityColor A.first l=D.col := a.target_mem.2.2.symm.trans b.target_mem.2.2
    exact D.missed _ ((eq ▸ a).trans b.symm)
  have dis : Pairwise (Disjoint on V) := by
    rintro (a|a) (b|b) ne
    · exact (ne rfl).elim
    · exact (notMeet b).symm
    · exact notMeet a
    · exact (A.disjoint (fun e=>ne (congrArg some e))).mono (fun _ h=>Walk.target_mem h) (fun _ h=>Walk.target_mem h)
  have H (n : I) : Walk (src n) (x n) (z n) := by cases n with
    | none => exact D.span
    | some j => exact W j
  have B : ColorArmBundle I col 0 r t := {
    region:=V,source:=x,target:=z,disjoint:=dis,colored:=within
    starts:=fun n=>by cases n with
      | none => exact D.inner
      | some j => exact (adjacent_latticeDist_le_one (Clock.neighbor_adjacent _)).trans one
    ends:=fun n=>by cases n with
      | none => exact D.far
      | some j => exact fy j
    walk:=fun n=>((H n).restrict_of_component (V:=V n) (fun _ h=>h)).mono inter_subset_right }
  have two (v:Bool) : ∃n,c n=v := by
    by_cases h:A.first=v
    · exact ⟨some 0,h⟩
    · refine ⟨some 1,?_⟩;change (!A.first)=v;cases e:A.first <;> cases v <;> simp_all
  obtain ⟨σ,hit⟩:=Nolin.relaxed_of_bundle (finSuccEquiv 4) sep col B c (two _) (two _) (fun _ _ h=>h)
  exact ⟨σ,by simpa only [show shiftConfig 0 u=u by funext z;simp [shiftConfig]] using hit⟩
#print axioms detached_to_five
end KiwiLean.R404.Triangular.GPSLocal

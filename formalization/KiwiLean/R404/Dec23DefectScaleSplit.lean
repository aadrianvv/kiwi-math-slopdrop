import KiwiLean.R404.Dec23DefectOuterSix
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
import KiwiLean.R404.Dec25CorridorLocalRectangularPattern

/-! Every non-diagonal local Boolean cell pattern gives an explicit
rectangular star decomposition. All rectangles in this decomposition
contain the WHOLE chosen pivot quadrant, not merely a vertex in their
closures. This matters when invoking ordinary simply connected polygon
cluster convergence on fixed inward- and outward-dilated rooms. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set

def spanAxis (l h c:ℤ)(q k:Bool):ℤ×ℤ :=
  if q=k then if q then (max l (c+1),h) else (l,min h c) else (l,h)

theorem spanAxis_exact (l h c z:ℤ)(q k:Bool) :
    (spanAxis l h c q k).1≤z ∧ z≤(spanAxis l h c q k).2 ↔
      (l≤z ∧ z≤h) ∧ (q=k → decide (c<z)=q) := by
  cases q <;> cases k <;> simp [spanAxis] <;> omega

def spanRect (u:Rect)(c:Site)(q k:Quadrant):Rect :=
  let X:=spanAxis u.xlo u.xhi c.1 q.1 k.1
  let Y:=spanAxis u.ylo u.yhi c.2 q.2 k.2
  ⟨X.1,X.2,Y.1,Y.2⟩

theorem spanRect_exact (u:Rect)(c z:Site)(q k:Quadrant) :
    z∈(spanRect u c q k).sites ↔ z∈u.sites ∧ spineBox q k (whichSide c z) := by
  have x:=spanAxis_exact u.xlo u.xhi c.1 z.1 q.1 k.1
  have y:=spanAxis_exact u.ylo u.yhi c.2 z.2 q.2 k.2
  unfold spanRect Rect.sites spineBox whichSide
  simp only [Set.mem_ofPred_eq] at *
  tauto

theorem star_leaf_decomposition (u:Rect)(c:Site)(χ:Quadrant→Bool)(star:commonQuadrant χ) :
    ∃q,χ q=true ∧ {z∈u.sites|χ (whichSide c z)=true} =
      ⋃ k:{k:Quadrant // χ k=true},(spanRect u c q k.val).sites ∧
        ∀k:{k:Quadrant // χ k=true},{z∈u.sites|whichSide c z=q} ⊆ (spanRect u c q k.val).sites := by
  obtain ⟨q,hq,all⟩:=star
  refine ⟨q,hq,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨uz,ok⟩
      exact mem_iUnion.mpr ⟨⟨whichSide c z,ok⟩,(spanRect_exact ..).mpr ⟨uz,
        fun h=>h.symm,fun h=>h.symm⟩⟩
    · intro yes
      obtain ⟨k,inside⟩:=mem_iUnion.mp yes
      obtain ⟨zu,v⟩:=(spanRect_exact ..).mp inside
      exact ⟨zu,all k.val k.property _ v⟩
  · rintro k z ⟨inU,eq⟩
    apply (spanRect_exact ..).mpr
    exact ⟨inU,eq.symm ▸ (show spineBox q k.val q from ⟨fun _=>rfl,fun _=>rfl⟩)⟩

#print axioms spanRect_exact
#print axioms star_leaf_decomposition
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam


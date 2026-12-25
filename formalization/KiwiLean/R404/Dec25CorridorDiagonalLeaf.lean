import KiwiLean.R404.Dec25CorridorLocalRectangularPattern

/-! A diagonal touching of two allowed quadrants is not a two-dimensional
simply connected room. Away from the one corner, every actual path
stays in ONE allowed rectangular quadrant, including all endpoint
orientations. Only one ordinary one-arm loss is needed for deleting
the microscopic bridge. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set

def sector (c:Site)(v:Quadrant):Set Site := {z | whichSide c z = v}

private theorem side_on_walk {D:Set Site}{c a b:Site}{χ:Quadrant→Bool}(diag:diagonal χ)
    (good:∀z∈D,χ (whichSide c z)=true ∧ z∉boxAround c 1)(w:Walk D a b) :
    whichSide c a=whichSide c b := by
  obtain ⟨start,chain⟩:=w
  induction chain with
  | refl => rfl
  | @tail x y old j ih =>
    have hx: x∈D:=(show Walk D a x from ⟨start,old⟩).target_mem
    exact ih.trans (diagonal_wont_jump diag (good x hx).1 (good y j.2).1 j.1 (good x hx).2)

theorem diagonal_leaf_read {D W P Q:Set Site}{c:Site}{χ:Quadrant→Bool}
    (diag:diagonal χ)(inside:∀z∈D,χ (whichSide c z)=true)(H:ℕ)
    (apart:∀a∈P,∀b∈Q,a∉boxAround c H ∨ b∉boxAround c H)
    (clear:¬across W (boxAround c 1) (boxAround c H)ᶜ):
    across (D∩W) P Q ↔ ∃v,χ v=true ∧ across ((D∩sector c v)∩W) P Q := by
  let safe:=D \ boxAround c 1
  have trim : across (D∩W) P Q ↔ across (safe∩W) P Q := by
    apply corner_edits (κ:=Unit) (small:=fun _=>boxAround c 1) (near:=fun _=>boxAround c H)
    · intro x hx
      exact ⟨fun h=>⟨h,hx ()⟩,fun h=>h.1⟩
    · exact fun _=>apart
    · exact fun _=>clear
  constructor
  · intro y
    obtain ⟨a,pa,b,qb,w⟩:=trim.mp y
    have same{z:Site}(h:Walk (safe∩W) a z):z∈sector c (whichSide c a) :=
      (side_on_walk diag (fun k g=>⟨inside k g.1.1,g.1.2⟩) h).symm
    refine ⟨_,inside a w.1.1.1,a,pa,b,qb,?_⟩
    apply (w.restrict_of_component (fun _=>same)).mono
    rintro z ⟨⟨⟨zd,_⟩,zw⟩,zs⟩
    exact ⟨⟨zd,zs⟩,zw⟩
  · rintro ⟨v,_,a,pa,b,qb,w⟩
    refine ⟨a,pa,b,qb,?_⟩
    apply w.mono
    rintro z ⟨⟨zd,_⟩,zw⟩
    exact ⟨zd,zw⟩

#print axioms diagonal_leaf_read
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam


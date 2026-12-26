import KiwiLean.R398.PeelBreach
import KiwiLean.R404.TriangularCylinderHarris

/-! Simultaneous stopping cells for a branching exploration on the actual
triangular configuration.  Freeze all open clusters accessible from a
prescribed exterior wire and their first layer.  This preserves the
full reached sets for *every* subwire, not just the observer at zero.
It leaves the colours in all the disjoint residual pockets unread. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.FreshForest
open Set MeasureTheory KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical

def unseen (V F:Set Site) : Set Site :=
  {z|z∈V ∧ ∀ y∈F,¬adjacent y z}

def pocket (V F:Set Site)(x:Site):Set Site :=
  {z|Walk (unseen V F) x z}

theorem pocket_disjoint {V F:Set Site}{x y:Site}
    (separate:¬Walk (unseen V F) x y) : Disjoint (pocket V F x) (pocket V F y) := by
  apply Set.disjoint_left.mpr
  intro z a b
  exact separate (Walk.trans a (Walk.symm b))

theorem pocket_subset (V F:Set Site)(x:Site) : pocket V F x⊆unseen V F :=
  fun _ walk=>Walk.target_mem walk

theorem subwire_reached {V W A:Set Site}(h:A⊆W)(w:Config):
    future V A w ⊆ future V W w := by
  rintro z ⟨s,hs,path⟩
  exact ⟨s,h hs,path.mono (union_subset_union Subset.rfl h)⟩

theorem stopped_wire {V W A:Set Site}{w v:Config}(sub:A⊆W)
    (eq : Set.EqOn w v (V \ unseen V (future V W w))) :
    future V A w=future V A v := by
  have move {a b:Config} (same:Set.EqOn a b (V \ unseen V (future V W w)))
      (one:w=a ∨ w=b) : future V A a⊆future V A b := by
    rintro z ⟨s,hs,hs',path⟩
    induction path with
    | refl => exact ⟨s,hs,Walk.refl (Or.inr hs)⟩
    | @tail x y pref edge ih =>
      have old : x∈future V W w := by
        rcases one with eqn|eqn
        · rw [eqn]
          exact subwire_reached sub a ⟨s,hs,⟨hs',pref⟩⟩
        · rw [eqn];exact subwire_reached sub b ih
      obtain ⟨p,hp,trace⟩:=ih
      refine ⟨p,hp,trace.tail edge.1 ?_⟩
      rcases edge.2 with bit|wired
      · rcases bit with ⟨col,available⟩
        have obs : y∈V \ unseen V (future V W w) := ⟨available,fun inside=>inside.2 x old edge.1⟩
        exact Or.inl ⟨(same obs).symm.trans col,available⟩
      · exact Or.inr wired
  exact Subset.antisymm (move eq (Or.inl rfl)) (move (fun _ m=>(eq m).symm) (Or.inr rfl))

/-- The subwire record can include the *whole shape* of the visible
frontier from any selection of boundary banks. -/
def outsideCell (V W F:Set Site)
    (pass : (Set Site → Set Site) → Prop) : Set Config :=
  {w|future V W w=F ∧ pass (fun A=>future V (A∩W) w)}

theorem cell_reads (V W F:Set Site)(pass:(Set Site → Set Site) → Prop):
    ReadsColors (V \ unseen V F) (outsideCell V W F pass) := by
  intro a b eq
  have go {w v:Config} (bits:Set.EqOn w v (V \ unseen V F))
      (h:w∈outsideCell V W F pass) : v∈outsideCell V W F pass := by
    obtain ⟨hF,prior⟩:=h
    have same : Set.EqOn w v (V \ unseen V (future V W w)) := by rwa [hF]
    have main : future V W w=future V W v := stopped_wire Subset.rfl same
    have all : (fun A=>future V (A∩W) w)=(fun A=>future V (A∩W) v) :=
      funext (fun A:Set Site =>stopped_wire inter_subset_right same)
    exact ⟨main.symm.trans hF,all ▸ prior⟩
  exact ⟨go eq,go (fun _ m=>(eq m).symm)⟩

#print axioms cell_reads
end KiwiLean.R404.Triangular.GPSPlane.FreshForest
end



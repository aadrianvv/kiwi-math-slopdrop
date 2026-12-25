import KiwiLean.R404.Dec25CorridorLocalRectangularPattern

/-! A three-quadrant pixel leaf is the union of two actual axial
rectangles. Away from its single reflex vertex, every exit from one
long arm to the other occurs in their overlap and at the correct exit
rail. The exceptional diagonal lattice jump is proved to lie within one
lattice layer, for all four orientations, with no reflection of the lattice. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set
open scoped Classical

def cartesianPattern (χ:Quadrant→Bool):Prop :=
  ∃ A B:Bool→Bool,∀v,χ v=(A v.1 && B v.2)
def elbowPattern (χ:Quadrant→Bool)(q:Quadrant):Prop :=
  ∀v,χ v=decide (v.1=q.1 ∨ v.2=q.2)

theorem rectangle_diagonal_or_elbow : ∀χ:Quadrant→Bool,
    cartesianPattern χ ∨ diagonal χ ∨ ∃q,elbowPattern χ q:=by
  unfold cartesianPattern diagonal elbowPattern
  decide

def axialHalf (d:Bool)(c x:ℤ):Prop:=if d then c<x else x≤c
def exitLevel (d:Bool)(c:ℤ):ℤ:=if d then c+1 else c
def elbowRoom (c:Site)(q:Quadrant)(b:Bool):Set Site:=
  if b then {z|axialHalf q.2 c.2 z.2} else {z|axialHalf q.1 c.1 z.1}
def elbowRail (c:Site)(q:Quadrant)(b:Bool)(x:Site):Prop:=
  if b then x.2=exitLevel q.2 c.2 else x.1=exitLevel q.1 c.1

theorem elbow_pattern_exact {χ:Quadrant→Bool}{q:Quadrant}(pat:elbowPattern χ q)
    (u:Rect)(c:Site):{z∈u.sites|χ (whichSide c z)=true}=
      u.sites∩(elbowRoom c q false∪elbowRoom c q true):=by
  ext z
  rw [Set.mem_sep_iff,pat,decide_eq_true_eq]
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> simp [whichSide,elbowRoom,axialHalf]

theorem elbow_turn {c x y:Site}{q:Quadrant}{b:Bool}
    (own:x∈elbowRoom c q b)(exit:y∉elbowRoom c q b)
    (other:y∈elbowRoom c q (!b))(step:adjacent x y):
    elbowRail c q b x ∧ (x∈elbowRoom c q (!b) ∨ x∈boxAround c 1):=by
  have within:y∈boxAround x 1:=adjacent_latticeDist_le_one step
  rw [boxAround_eq_prod] at within
  obtain ⟨⟨xl,xh⟩,yl,yh⟩:=within
  rcases q with ⟨u,v⟩
  constructor
  · cases b <;> cases u <;> cases v <;> simp [elbowRail,elbowRoom,axialHalf,exitLevel] at own exit ⊢ <;> omega
  by_cases h:x∈elbowRoom c (u,v) (!b)
  · exact .inl h
  right
  rw [boxAround_eq_prod]
  change (c.1-1≤x.1 ∧ x.1≤c.1+1) ∧ c.2-1≤x.2 ∧ x.2≤c.2+1
  cases b <;> cases u <;> cases v <;> simp [elbowRoom,axialHalf] at h own exit other <;> omega

theorem elbow_opposite_apart {c a f:Site}{q:Quadrant}{b:Bool}{r h:ℕ}
    (own:elbowRail c q b a)(other:elbowRail c q (!b) f)
    (remote:a∉boxAround c (r+h+2)):
    Disjoint (boxAround f r) (boxAround a h):=by
  apply disjoint_left.mpr
  intro z hz hza
  apply remote
  rw [boxAround_eq_prod] at hz hza ⊢
  obtain ⟨⟨f1,f2⟩,f3,f4⟩:=hz
  obtain ⟨⟨a1,a2⟩,a3,a4⟩:=hza
  rcases q with ⟨u,v⟩
  cases u <;> cases v <;> cases b <;> simp [elbowRail,exitLevel] at own other <;> constructor <;> constructor <;> omega

#print axioms rectangle_diagonal_or_elbow
#print axioms elbow_pattern_exact
#print axioms elbow_turn
#print axioms elbow_opposite_apart
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam


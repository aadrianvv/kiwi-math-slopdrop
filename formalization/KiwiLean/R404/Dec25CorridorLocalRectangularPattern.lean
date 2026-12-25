import KiwiLean.R404.Dec25CorridorRailGeometry

/-! Any Boolean cell domain, including touching deleted cells of a coarse
mask, has only sixteen local patterns once the grid is finer than the
distinct cut-coordinate spacings. Except for opposite quadrants each
nonempty pattern is covered by rectangles with a COMMON full quadrant.
The remaining diagonal pinch can use at most a one-site corner crossing. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set RimRead
open scoped Classical

abbrev Quadrant := Bool×Bool
def whichSide (c z:Site):Quadrant := (decide (c.1<z.1),decide (c.2<z.2))

theorem local_cell_pattern {X Y:Finset ℤ}{D:Set Site}(db:FixedBy X Y D)(U:Rect)(c:Site)
    (xc:∀a∈X,a<U.xlo ∨ U.xhi≤a ∨ a=c.1) (yc:∀b∈Y,b<U.ylo ∨ U.yhi≤b ∨ b=c.2) :
    ∃pattern:Quadrant→Bool,∀z∈U.sites, (z∈D ↔ pattern (whichSide c z)=true) := by
  let χ(v:Quadrant):Prop:=∃z∈U.sites, whichSide c z=v ∧ z∈D
  refine ⟨fun v=>decide (χ v),?_⟩
  intro z hz
  rw [decide_eq_true_eq]
  constructor
  · intro h; exact ⟨z,hz,rfl,h⟩
  rintro ⟨y,hy,eq,dy⟩
  obtain ⟨y1,y2,y3,y4⟩:=hy
  obtain ⟨z1,z2,z3,z4⟩:=hz
  have xeq:c.1<y.1 ↔ c.1<z.1:= by
    have :=congrArg Prod.fst eq
    simpa only [whichSide,decide_eq_decide] using this
  have yeq:c.2<y.2 ↔ c.2<z.2:= by
    have :=congrArg Prod.snd eq
    simpa only [whichSide,decide_eq_decide] using this
  apply (db y z ?_ ?_).mp dy
  · intro a ha; rcases xc a ha with t|t|rfl <;> omega
  · intro b hb; rcases yc b hb with t|t|rfl <;> omega

def spineBox (q k v:Quadrant):Prop := (q.1=k.1 → v.1=q.1) ∧ (q.2=k.2 → v.2=q.2)
def diagonal (χ:Quadrant→Bool):Prop :=
  ∀v w,χ v=true → χ w=true → (v.1=w.1 ↔ v.2=w.2)
def commonQuadrant (χ:Quadrant→Bool):Prop :=
  ∃q,χ q=true ∧ ∀ k,χ k=true → ∀v,spineBox q k v → χ v=true

theorem classify_patterns : ∀χ:Quadrant→Bool, diagonal χ ∨ commonQuadrant χ := by
  unfold diagonal commonQuadrant spineBox
  decide

private theorem close_coord {c a b:ℤ}(f:a-b≤1)(g:b-a≤1)
    (diff:decide (c<a)≠decide (c<b)) : (a-c).natAbs≤1 ∧ (b-c).natAbs≤1 := by
  by_cases q:c<a <;> by_cases k:c<b <;> simp [q,k] at diff <;> omega

theorem diagonal_wont_jump {χ:Quadrant→Bool} (diag:diagonal χ){c x y:Site}
    (xs:χ (whichSide c x)=true)(ys:χ (whichSide c y)=true)
    (step:adjacent x y)(safe:x∉boxAround c 1) : whichSide c x=whichSide c y := by
  have near : y ∈ boxAround x 1 := adjacent_latticeDist_le_one step
  rw [boxAround_eq_prod] at near
  obtain ⟨⟨u,v⟩,s,t⟩:=near
  by_contra diff
  have e:=diag _ _ xs ys
  have h1: (whichSide c x).1 ≠ (whichSide c y).1 :=
    fun h=>diff (Prod.ext h (e.mp h))
  have h2: (whichSide c x).2 ≠ (whichSide c y).2 :=
    fun h=>h1 (e.mpr h)
  have xc:=close_coord (c:=c.1) (a:=x.1) (b:=y.1) (by omega) (by omega) h1
  have yc:=close_coord (c:=c.2) (a:=x.2) (b:=y.2) (by omega) (by omega) h2
  exact safe (max_le xc.1 yc.1)

#print axioms local_cell_pattern
#print axioms classify_patterns
#print axioms diagonal_wont_jump
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end


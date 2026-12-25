import KiwiLean.R404.Dec25CorridorSlitRectangles
import KiwiLean.R404.Dec25CorridorSeamGrid
import KiwiLean.R404.Dec25CorridorSeamCorners

/-! The only omitted points of a generic two-rail cut in an arbitrary
Boolean combination of finitely many axial rectangles are near a fixed
finite grid of rail/edge intersections. Its size is independent of mesh
and of the number of regular gates. No individual separation from every
site, hole, or bank is a residual hypothesis. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set
open scoped Classical

def FixedBy (X Y:Finset ℤ) (D:Set Site) : Prop :=
  ∀ (u v : Site), (∀ i ∈ X, (u.1 ≤ i) ↔ (v.1 ≤ i)) →
    (∀ i ∈ Y, (u.2 ≤ i) ↔ (v.2 ≤ i)) → ((u ∈ D) ↔ (v ∈ D))

theorem rectangle_fixed (R:Rect) {X Y:Finset ℤ}
    (xl:R.xlo-1∈X) (xh:R.xhi∈X) (yl:R.ylo-1∈Y) (yh:R.yhi∈Y) :
    FixedBy X Y R.sites := by
  intro u v x y
  have a:=x _ xl; have b:=x _ xh; have c:=y _ yl; have d:=y _ yh
  change (_≤_ ∧ _≤_ ∧ _≤_ ∧ _≤_) ↔ (_≤_ ∧ _≤_ ∧ _≤_ ∧ _≤_)
  omega

theorem FixedBy.sdiff {X Y:Finset ℤ}{D E:Set Site} (d:FixedBy X Y D)(e:FixedBy X Y E) :
    FixedBy X Y (D\E) := fun _ _ x y=>and_congr (d _ _ x y) (not_congr (e _ _ x y))

theorem FixedBy.union {X Y:Finset ℤ}{D E:Set Site}(d:FixedBy X Y D)(e:FixedBy X Y E) :
    FixedBy X Y (D∪E) := fun _ _ x y=>or_congr (d _ _ x y) (e _ _ x y)

theorem FixedBy.inter {X Y:Finset ℤ}{D E:Set Site}(d:FixedBy X Y D)(e:FixedBy X Y E) :
    FixedBy X Y (D∩E) := fun _ _ x y=>and_congr (d _ _ x y) (e _ _ x y)

def offLevels (S:Finset ℤ) (x:ℤ)(w:ℕ) : Prop :=
  ∀i∈S,i < x-(w:ℤ) ∨ x+(w:ℤ) < i

theorem stable_tile {X Y:Finset ℤ}{D:Set Site}{z v:Site}{w:ℕ}
    (d:FixedBy X Y D) (x:offLevels X z.1 w) (y:offLevels Y z.2 w)
    (near:v∈boxAround z w) : v∈D ↔ z∈D := by
  rw [boxAround_eq_prod] at near
  obtain ⟨⟨a,b⟩,e,f⟩:=near
  apply d
  · intro j hj; rcases x j hj with h|h <;> omega
  · intro j hj; rcases y j hj with h|h <;> omega

abbrev RailI (lo hi base:ℤ)(r n w:ℕ)(Y:Finset ℤ)(D:Set Site) :=
  {i : Bool × Fin n // center lo hi base r i ∈ D ∧ offLevels Y (center lo hi base r i).2 w}

def pointOf {lo hi base:ℤ}{r n w:ℕ}{Y:Finset ℤ}{D:Set Site}
    (i:RailI lo hi base r n w Y D) : Site := center lo hi base r i.val
def sideOf {lo hi base:ℤ}{r n w:ℕ}{Y:Finset ℤ}{D:Set Site}
    (i:RailI lo hi base r n w Y D) : Bool := i.val.1
def railCorner (lo hi:ℤ)(Y:Finset ℤ)(k:Bool×{y//y∈Y}) : Site := (rail lo hi k.1,k.2.val)

theorem rectangular_gate_cover {X Y:Finset ℤ}{D:Set Site}{lo hi base:ℤ}{r n w:ℕ}
    (d:FixedBy X Y D) (clear:∀b,offLevels X (rail lo hi b) w) (pos:0<r) (rw':r≤w)
    (span:∀z∈D,base≤z.2 ∧ z.2<base+((n*r:ℕ):ℤ)) :
    ∀ b z,z∈D → z.1=rail lo hi b →
    (∃ i : RailI lo hi base r n w Y D,sideOf i=b ∧ z∈boxAround (pointOf i) r) ∨
    ∃ k:Bool×{y//y∈Y},z∈boxAround (railCorner lo hi Y k) (r+w) := by
  intro b z inside railz
  obtain ⟨i,ib,patch⟩:=row_cover pos railz (span z inside).1 (span z inside).2
  by_cases y:offLevels Y (center lo hi base r i).2 w
  · have big : z∈boxAround (center lo hi base r i) w:=(show latticeDist _ z≤r from patch).trans rw'
    have cen: center lo hi base r i ∈ D:=(stable_tile d (clear i.1) y big).mp inside
    exact .inl ⟨⟨i,cen,y⟩,ib,patch⟩
  · obtain ⟨e,he,low,high⟩ : ∃e∈Y,(center lo hi base r i).2-w≤e ∧ e≤(center lo hi base r i).2+w := by
      simpa only [offLevels,not_forall,Classical.not_imp,not_or,not_lt,exists_prop] using y
    refine .inr ⟨(b,⟨e,he⟩),?_⟩
    rw [boxAround_eq_prod] at patch ⊢
    obtain ⟨_,u,v⟩:=patch
    change (rail lo hi b-((r+w:ℕ):ℤ)≤z.1 ∧ z.1≤rail lo hi b+((r+w:ℕ):ℤ)) ∧
      e-((r+w:ℕ):ℤ)≤z.2 ∧ z.2≤e+((r+w:ℕ):ℤ)
    omega

theorem rectangular_gate_buffer {X Y:Finset ℤ}{D:Set Site}{lo hi base:ℤ}{r n w:ℕ}
    (d:FixedBy X Y D)(cl:∀b,offLevels X (rail lo hi b) w)(i:RailI lo hi base r n w Y D) :
    boxAround (pointOf i) w ⊆ D :=
  fun _ h=>(stable_tile d (cl i.val.1) i.property.2 h).mpr i.property.1

theorem rectangular_terminal_safe {X Y:Finset ℤ}{D P:Set Site}{lo hi base:ℤ}{r n w:ℕ}
    (term:FixedBy X Y P)(cl:∀b,offLevels X (rail lo hi b) w)(rw':r≤w) :
    TerminalSafe P (fun i:RailI lo hi base r n w Y D=>boxAround (pointOf i) r)
      (fun i=>boxAround (pointOf i) w) := by
  intro i
  have pass : ∀z∈boxAround (pointOf i) w,z∈P ↔ pointOf i∈P :=
    fun z h=>stable_tile term (cl i.val.1) i.property.2 h
  by_cases hit:pointOf i∈P
  · exact .inl (fun _ hz=>(pass _ ((show latticeDist _ _≤r from hz).trans rw')).mpr hit)
  · exact .inr (disjoint_left.mpr (fun z hz bd=>hit ((pass z bd).mp hz)))

theorem bank_gap_of_far {κ:Type*} {P Q:Set Site}{H:ℕ}(k:κ→Site)
    (far:∀x∈P,∀y∈Q,2*H<latticeDist x y) : BankGap P Q (fun i=>boxAround (k i) H) := by
  intro i x xp y yq
  by_contra! h
  have m:=latticeDist_triangle x (k i) y
  rw [latticeDist_comm x (k i)] at m
  have a:latticeDist (k i) x≤H:=h.1
  have b:latticeDist (k i) y≤H:=h.2
  have := far x xp y yq
  omega

#print axioms rectangular_gate_cover
#print axioms rectangular_gate_buffer
#print axioms rectangular_terminal_safe
#print axioms bank_gap_of_far
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

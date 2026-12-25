import KiwiLean.R404.Dec25CorridorClippedPaint
import KiwiLean.R404.TriangularShortcutClosedArms

/-! A macroscopic cluster grazing a straight wall without hitting it costs
two genuine disjoint closed arms in the original half-plane as well as a
real open arm. Only the exterior of the wall is wired. Neither of the
closed paths can use a single artificial site. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Corridor Set
open scoped Classical

def upperHalf (c : Site) : Set Site := {z | c.2≤z.2}
def backed (c : Site) (u : Config) : Config := fun z=>if z∈upperHalf c then u z else true
def wallRoom (c : Site) (t : ℕ) (u : Config) : Set Site :=
  (openSites u ∩ upperHalf c) ∩ boxAround c t

def wallMiss (c : Site) (r t : ℕ) (u : Config) : Prop :=
  ∃ x ∈ boxAround c r, ∃ a ∉ boxAround c t,
    Walk (wallRoom c (t+1) u) x a ∧
    ∀ b : Site,b.2=c.2 → ¬ Walk (wallRoom c (t+1) u) x b

private theorem next_height {x y : Site} (e:adjacent x y) : x.2≤y.2+1 := by
  rcases e with ⟨_,h⟩|⟨_,h⟩|⟨j,h⟩
  · omega
  · have := abs_le.mp h.le; omega
  · have := abs_le.mp h.le; omega

private theorem wire_misses {c x y : Site} {u : Config} {T:ℕ}
    (inside : x∈upperHalf c) (outside : y∉upperHalf c)
    (miss : ∀ b : Site,b.2=c.2 → ¬Walk (wallRoom c T u) x b) :
    ¬Walk (openSites (backed c u) ∩ boxAround c T) x y := by
  intro path
  rcases path.stay_or_first_exit inside with full|⟨a,b,part,edge,_,out⟩
  · exact outside full.target_mem.2
  have ha : c.2≤a.2 := part.target_mem.2
  have hb : ¬c.2≤b.2 := out
  have adj:=next_height edge
  apply miss a (by omega)
  apply part.mono
  rintro z ⟨⟨col,box⟩,inz⟩
  exact ⟨⟨by simpa only [openSites,mem_ofPred_eq,backed,ite_eq_left inz] using col,inz⟩,box⟩

private theorem outside_wire (c:Site)(r t:ℕ)(start:1≤r) :
    ∃y∈boxAround c r,y∉upperHalf c ∧ ∃v∉boxAround c t,
        Walk ((upperHalf c)ᶜ ∩ boxAround c (t+1)) y v := by
  let y:Site:=(c.1,c.2-1)
  let v:Site:=(c.1,c.2-((t:ℤ)+1))
  refine ⟨y,?_,?_,v,?_,?_⟩
  · rw [boxAround_eq_prod]
    change (c.1-r≤c.1 ∧ c.1≤c.1+r) ∧ c.2-r≤c.2-1 ∧ c.2-1≤c.2+r
    omega
  · change ¬c.2≤c.2-1; omega
  · rw [boxAround_eq_prod]
    change ¬ ((c.1-t≤c.1 ∧ c.1≤c.1+t) ∧ c.2-t≤c.2-((t:ℤ)+1) ∧ c.2-((t:ℤ)+1)≤c.2+t)
    omega
  · apply walk_between_axis (fun a=>(c.1,a)) (fun a=>Or.inr (Or.inl ⟨rfl,by change |a+1-a|=1; simp⟩))
    intro a lo hi
    constructor
    · change ¬c.2≤a
      omega
    · rw [boxAround_eq_prod]
      change (c.1-((t+1:ℕ):ℤ)≤c.1 ∧ c.1≤c.1+((t+1:ℕ):ℤ)) ∧ c.2-((t+1:ℕ):ℤ)≤a ∧ a≤c.2+((t+1:ℕ):ℤ)
      omega

theorem missed_wall_arms {c:Site}{r t:ℕ}{u:Config}(start:1≤r)(step:r+1≤t)
    (hit:wallMiss c r t u) :
    TwoClosedArms (backed c u) c (r+1) t ∧
      ∃x∈boxAround c (r+1),∃a,latticeDist c a=t ∧ Walk (wallRoom c t u) x a := by
  obtain ⟨x,small,a,far,w,miss⟩:=hit
  obtain ⟨y,ys,yo,v,vf,z⟩:=outside_wire c r t start
  constructor
  · have ww : Walk (openSites (backed c u) ∩ boxAround c (t+1)) x a := by
      apply w.mono
      rintro s ⟨⟨col,inside⟩,bd⟩
      exact ⟨by simpa only [openSites,mem_ofPred_eq,backed,ite_eq_left inside] using col,bd⟩
    have zz : Walk (openSites (backed c u) ∩ boxAround c (t+1)) y v := by
      apply z.mono
      intro s g
      exact ⟨by simp only [openSites,mem_ofPred_eq,backed,ite_eq_right g.1],g.2⟩
    exact twoClosedArms_of_no_shortcut step (Nat.le_succ _) small ys ww zz far vf
      (wire_misses w.1.1.2 yo miss)
  · obtain ⟨b,beq,q⟩:=walk_first_hit_radius_prefix w ((show latticeDist c x≤r from small).trans (by omega)) far
    refine ⟨x,(show latticeDist c x≤r from small).trans (Nat.le_succ r),b,beq,?_⟩
    apply q.mono
    intro s hs
    exact ⟨hs.1.1,hs.2⟩

theorem backed_dark {c z:Site}{u:Config}(h:backed c u z=false) : z∈upperHalf c ∧ u z=false := by
  by_cases inside:z∈upperHalf c
  · exact ⟨inside,by simpa only [backed,ite_eq_left inside] using h⟩
  · simp only [backed,ite_eq_right inside,Bool.true_eq_false] at h

#print axioms missed_wall_arms
#print axioms backed_dark
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

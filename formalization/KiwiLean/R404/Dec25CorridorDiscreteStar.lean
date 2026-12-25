import KiwiLean.R404.Dec25CorridorSlitRectangles
import KiwiLean.R404.Dec25CorridorClippedPaint
import KiwiLean.R398.ArmDomain

/-! A union of axis rectangles with a common lattice center is an
actual finite triangular-lattice domain: every complementary site has
an explicit path to infinity in the complement. This also turns a
boundary-only outer approximation into an inclusion of the WHOLE
discretized room, without assuming its lattice interior converges. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Corridor Set
open scoped Classical

def downTo (c:Site)(S:Set Site):Prop :=
  ∀v∈S,∀z,coordBetween c z v → z∈S

theorem boxUnion_downTo {I:Type*}(V:I→Rect)(c:Site)(hc:∀i,c∈(V i).sites) :
    downTo c (⋃i,(V i).sites):=by
  intro v hv z bz
  obtain ⟨i,iv⟩:=mem_iUnion.mp hv
  obtain ⟨a,b,d,e⟩:=hc i
  obtain ⟨f,g,h,j⟩:=iv
  obtain ⟨l,m,n,o⟩:=bz
  exact mem_iUnion.mpr ⟨i,by
    change (V i).xlo≤z.1 ∧ z.1≤(V i).xhi ∧ (V i).ylo≤z.2 ∧ z.2≤(V i).yhi
    omega⟩

/-- Take the horizontal direction away from the kernel. A fresh vertex
on this ray cannot lie in the domain: otherwise the original missing
vertex would be between it and the kernel. -/
theorem exterior_ray {S:Set Site}{c x:Site}(down:downTo c S)(outside:x∉S)(n:ℕ) :
    ∃y,Walk Sᶜ x y ∧ n≤siteRadius y := by
  let m:ℤ:=x.1.natAbs+n
  let p:ℤ:=if c.1≤x.1 then m else -m
  let f:ℤ→Site:=fun t=>(t,x.2)
  have w:Walk Sᶜ (f x.1) (f p):=by
    apply walk_between_axis
    · intro t
      exact Or.inl ⟨by change |t+1-t|=1; simp,rfl⟩
    · intro t ht hs
      change f t ∉ S
      intro yes
      apply outside (down (f t) yes x ?_)
      change min c.1 t≤x.1 ∧ x.1≤max c.1 t ∧ min c.2 x.2≤x.2 ∧ x.2≤max c.2 x.2
      have q:x.1≤m:=by dsimp [m];omega
      have q':-m≤x.1:=by dsimp [m];omega
      by_cases up:c.1≤x.1
      · simp only [p,ite_eq_left up] at ht hs
        omega
      · simp only [p,ite_eq_right up] at ht hs
        omega
  refine ⟨f p,w,?_⟩
  change n≤max p.natAbs x.2.natAbs
  have bound:n≤m.natAbs:=by dsimp [m];omega
  by_cases up:c.1≤x.1 <;> simp [p,up] <;> omega

theorem star_is_digital_domain {I:Type*}[Finite I][Nonempty I](V:I→Rect)
    (center:∀i,(0:Site)∈(V i).sites):KiwiLean.R398.Arm.Domain (⋃i,(V i).sites) := by
  have down:=boxUnion_downTo V 0 center
  refine ⟨Set.finite_iUnion (fun i=>?_ ),mem_iUnion.mpr ⟨Classical.arbitrary I,center _⟩,?_,?_⟩
  · have eq:(V i).sites=Icc (V i).xlo (V i).xhi ×ˢ Icc (V i).ylo (V i).yhi := by
      ext z; change (_∧_∧_∧_) ↔ ((_∧_)∧(_∧_)); tauto
    rw [eq]; exact (Set.finite_Icc ..).prod (Set.finite_Icc ..)
  · intro x hx
    apply walk_in_coordinate_interval
    exact fun z bz=>down x hx z bz
  · intro x hx R
    obtain ⟨n,hn⟩:=exists_nat_gt (2*R)
    obtain ⟨y,w,large⟩:=exterior_ray down hx n
    exact ⟨y,w,by linarith only [hn,(show (n:ℝ)≤siteRadius y by exact_mod_cast large),latticeRadius_le_twice_euclidean y]⟩

theorem boundary_suffices_for_outer {D S:Set Site}{c:Site}(fd:D.Finite)(down:downTo c S)
    (outer:∀x∈D,(∃y∉D,adjacent x y)→x∈S):D⊆S := by
  intro x hx
  by_contra outside
  let m:=fd.toFinset.sup siteRadius
  obtain ⟨y,w,large⟩:=exterior_ray down outside (m+1)
  have out:y∉D:=by
    intro hy
    have le:siteRadius y≤m:=Finset.le_sup (fd.mem_toFinset.mpr hy)
    omega
  rcases w.stay_or_first_exit hx with stayed|⟨b,v,pre,edge,_,ov⟩
  · exact out stayed.target_mem.2
  · exact pre.target_mem.1 (outer b pre.target_mem.2 ⟨v,ov,edge⟩)

#print axioms star_is_digital_domain
#print axioms boundary_suffices_for_outer
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end


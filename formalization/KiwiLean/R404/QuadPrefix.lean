import KiwiLean.R404.QuadSegment

/-! Closure under intersections of actual positive segment
tests with a common floor and two independently clipped shores. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Prefix
open KiwiLean.R404.Triangular.QuadLimit

variable {w : ℕ} {b h g : ℤ}

theorem merge (low : -(3*(w:ℤ)) ≤ b) (hi : h ≤ 3*(w:ℤ)) (top : g ≤ 3*(w:ℤ))
    (l r u v : ℤ) (n : ℕ) :
    observe w b h l r n ∩ observe w b g u v n =
      observe w b (min h g) (min l u) (min r v) n := by
  have sm : -(3*((w*n+2:ℕ):ℤ)) < b*n := by
    have le := mul_le_mul_of_nonneg_right low (Int.natCast_nonneg n)
    push_cast
    linarith
  have up {x : ℤ} (e : x ≤ 3*(w:ℤ)) : x*n ≤ 3*((w*n+2:ℕ):ℤ) := by
    have le := mul_le_mul_of_nonneg_right e (Int.natCast_nonneg n)
    push_cast
    linarith
  have m (x y : ℤ) : min x y * n = min (x*n) (y*n) :=
    (monotone_mul_right_of_nonneg (Int.natCast_nonneg n)).map_min
  rw [read,read,read,← preimage_inter,posts_min (by omega) sm (up hi) (up top),m,m,m]

def tests (w : ℕ) (b : ℤ) : Set Signal :=
  {E | ∃ h l r : ℤ, h ≤ 3*(w:ℤ) ∧ b < l ∧ l ≤ h ∧ b < r ∧ r ≤ h ∧ E = observe w b h l r}

theorem admissible (wp : 0 < w) (b : ℤ) : tests w b ⊆ segments := by
  rintro _ ⟨h,l,r,_,bl,lh,br,rh,rfl⟩
  refine ⟨box w b h,west w b l,east w b r,true,?_,?_,?_,Or.inl ⟨rfl,bl⟩,
    Or.inl ⟨rfl,br⟩,disjoint_left.mpr ?_,rfl⟩
  · exact ⟨by unfold box;dsimp;omega,bl.trans_le lh⟩
  · exact ⟨le_rfl,by dsimp [west,box];omega,le_rfl,lh⟩
  · exact ⟨by dsimp [east,box];omega,le_rfl,le_rfl,rh⟩
  intro x a c
  simp only [west,east,Rect.sites,Set.mem_ofPred_eq] at a c
  omega

theorem closed (low : -(3*(w:ℤ)) ≤ b) {A C : Signal}
    (a : A ∈ tests w b) (c : C ∈ tests w b) : (fun n => A n ∩ C n) ∈ tests w b := by
  obtain ⟨h,l,r,hi,bl,lh,br,rh,rfl⟩ := a
  obtain ⟨g,u,v,top,bu,ug,bv,vg,rfl⟩ := c
  exact ⟨_,_,_,(min_le_left h g).trans hi,lt_min bl bu,min_le_min lh ug,
    lt_min br bv,min_le_min rh vg,funext (merge low hi top l r u v)⟩

#print axioms closed

end Banks.Exact.Prefix
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment

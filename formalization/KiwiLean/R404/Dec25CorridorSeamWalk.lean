import KiwiLean.R404.TriangularPaths

/-! Exact hysteretic decomposition of a finite triangular walk through two
overlapping closed strips. Changing from the left room to the right is
permitted only on the far (upper-coordinate) rail, and conversely. Every
leg between consecutive switches therefore crosses the full overlap, no
matter how often the initial walk oscillates near either rail. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set Relation

/-- False denotes the left room, true the right room. -/
def room (lo hi : ℤ) (b : Bool) : Set Site :=
  if b then {z | lo ≤ z.1} else {z | z.1 ≤ hi}

def rail (lo hi : ℤ) (b : Bool) : ℤ := if b then lo else hi

/-- A stop is either the starting vertex in its designated room, or a switch
after a real monochromatic walk in the current room ending on its far rail. -/
inductive Stops (D : Set Site) (lo hi : ℤ) (a : Site) (first : Bool) : Bool → Site → Prop
  | start : Stops D lo hi a first first a
  | clear {b : Bool} {j z : Site} (prior : Stops D lo hi a first b j)
      (w : Walk (D ∩ room lo hi b) j z) (f : z.1 = rail lo hi b) :
      Stops D lo hi a first (!b) z

private theorem adjacent_delta {x y : Site} (h : adjacent x y) :
    y.1 ≤ x.1 + 1 ∧ x.1 ≤ y.1 + 1 := by
  rcases h with ⟨H,_⟩ | ⟨H,_⟩ | ⟨_,H⟩
  · have := abs_le.mp H.le; omega
  · omega
  · have := abs_le.mp H.le; omega

private theorem switch_step {lo hi : ℤ} (gap : lo ≤ hi) {b : Bool} {x y : Site}
    (xs : x ∈ room lo hi b) (ys : y ∉ room lo hi b) (edge : adjacent x y) :
    x.1 = rail lo hi b ∧ x ∈ room lo hi (!b) ∧ y ∈ room lo hi (!b) := by
  obtain ⟨up,dn⟩ := adjacent_delta edge
  cases b <;> simp only [room, rail, Bool.false_eq_true, Bool.not_false, Bool.not_true,
    ite_true, ite_false, Set.mem_ofPred_eq, not_le] at * <;> omega

/-- On physical paths the switches may genuinely be taken exactly on rails.
There is no mesh-size or graph simplicity assumption. -/
theorem split_walk {D : Set Site} {lo hi : ℤ} (gap : lo ≤ hi) {a z : Site} {first : Bool}
    (start : a ∈ room lo hi first) (p : Walk D a z) :
    ∃ b j, Stops D lo hi a first b j ∧ Walk (D ∩ room lo hi b) j z := by
  obtain ⟨base, chain⟩ := p
  induction chain with
  | refl => exact ⟨first,a,.start,Walk.refl ⟨base,start⟩⟩
  | @tail x y _ edge ih =>
    obtain ⟨b,j,st,w⟩ := ih
    by_cases keep : y ∈ room lo hi b
    · exact ⟨b,j,st,w.tail edge.1 ⟨edge.2,keep⟩⟩
    obtain ⟨f,xn,yn⟩ := switch_step gap w.target_mem.2 keep edge.1
    have localStart : Walk (D ∩ room lo hi (!b)) x x := Walk.refl ⟨w.target_mem.1,xn⟩
    exact ⟨!b,x,.clear st w f,localStart.tail edge.1 ⟨edge.2,yn⟩⟩

theorem stops_walk {D : Set Site} {lo hi : ℤ} {a z : Site} {first b : Bool}
    (base : a ∈ D) (s : Stops D lo hi a first b z) : Walk D a z := by
  induction s with
  | start => exact Walk.refl base
  | clear _ w _ ih => exact ih.trans (w.mono (fun _ h => h.1))

theorem stops_entry {D : Set Site} {lo hi : ℤ} {a z : Site} {first b : Bool}
    (s : Stops D lo hi a first b z) :
    (b = first ∧ z = a) ∨ z.1 = rail lo hi (!b) := by
  cases s with
  | start => exact Or.inl ⟨rfl,rfl⟩
  | clear _ _ f => exact Or.inr (by simpa using f)

/-- A completed noninitial leg travels at least the width of the overlap
in the first coordinate alone. -/
theorem interrail_dist {lo hi : ℤ} (gap : lo ≤ hi) {x z : Site} {b : Bool}
    (left : x.1 = rail lo hi (!b)) (right : z.1 = rail lo hi b) :
    |z.1-x.1| = hi-lo := by
  cases b
  · change x.1=lo at left; change z.1=hi at right
    rw [left,right,abs_of_nonneg (by omega)]
  · change x.1=hi at left; change z.1=lo at right
    rw [left,right,abs_of_nonpos (by omega)]; omega

#print axioms split_walk
#print axioms stops_entry
#print axioms interrail_dist
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam

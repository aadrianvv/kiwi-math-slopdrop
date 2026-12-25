import KiwiLean.R404.RingRoughRouteLink

/-! Every actual radial configuration outside the sparse obstruction
passes the finite sector test. This is the lower side of the
observation sandwich. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Clock Corridor Seam.Arms Nolin Nolin.Gates RimRead
open scoped Classical

variable {l r h s : ℕ} {R : ℝ} {u : Config}

theorem radial_observed (scale : RoadScale l r h s R) (clear : good l r h u)
    (present : u ∈ radial R s) : observe l r R u := by
  obtain ⟨A⟩ := present
  have high := scale.high
  have low := scale.low
  have rp : 0 < R := by linarith only [high,Nat.cast_nonneg (α:=ℝ) (2*(l*r)+h+3)]
  have room (n : ℕ) (small : n ≤ l*r) : boxAround 0 n ⊆ inside R :=
    fun z hz => scale.room ((show latticeDist 0 z ≤ n from hz).trans (by omega))
  obtain ⟨C⟩ := cut_routes A rp (show 2 ≤ l*r by omega) (by omega) (room _ le_rfl)
    (fun i => by have := A.remote scale i;omega)
  obtain ⟨L,order,hit⟩ := C.labels scale clear
  have tail (i) : Walk (diskColor R (l*r-1) u (parityColor C.phase i))
      (C.x i) (A.last (C.perm i)) := by
    refine (C.leg i).mono ?_
    intro z hz
    have mem := C.sub i hz.1
    refine ⟨(A.sub _ mem).1,?_,(A.color _ _ mem).trans (C.colors i)⟩
    intro close
    have ne : latticeDist 0 z ≤ l*r-1 := close
    rcases hz.2 with same | far
    · have eq : z = C.x i := same
      rw [eq,C.rim] at ne
      omega
    exact far (show latticeDist 0 z ≤ l*r by omega)
  have last (i) : R-1 ≤ euclideanRadius (A.last (C.perm i)) := by
    linarith only [A.far (C.perm i),adjacent_euclideanRadius_le (A.edge (C.perm i))]
  refine ⟨C.phase,L,order,fun i => ⟨_,hit i,_,last i,tail i⟩,?_⟩
  rintro i j ne col k ⟨left,right⟩
  have eq := (C.colors i).trans (col.trans (C.colors j).symm)
  apply A.no_link (room _ (by omega)) (C.perm.injective.ne ne) eq
  rw [C.colors i]
  rw [← col] at right
  exact road_join scale clear (hit i) (hit j) (last i) (last j)
    (tail i) (by rw [col]; exact tail j) left right

#print axioms radial_observed
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim

import KiwiLean.R412.SearchStoredRuler
import KiwiLean.R412.SearchForestAllPrepared
/-! Raw dimensions of rejected as well as accepted test axes. All restricted
graph distances and every sampled predecessor loop are bounded by the actual
augmented vertex count, without assuming that any guessed ruler is valid. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter Adaptive
variable {X:Type} [Fintype X] [DecidableEq X] {h:ℕ}
theorem rank_cap (g:Adj X) (x y:X) : rank g x y≤Fintype.card X := by
  unfold rank least;split
  next h =>exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1)
  next =>exact Nat.zero_le _
theorem route_cap (b:Shape h) (g:Adj X) (c:b.Clues X) (r:ℕ) (tag:b.Points (X:=X)→b.Palette) (e:b.Cells) :
    b.routeLength g c r tag e≤Fintype.card (b.Points (X:=X)) := rank_cap ..
theorem intervals_cap (D m:ℕ) : ProjectionAxis.intervals D m≤m+1 := by
  exact max_le (by omega) ((Nat.div_le_self ..).trans (Nat.le_succ _))
theorem ruler_cap (b:Shape h) (g:Adj X) (c:b.Clues X) (D:ℕ) (tag:b.Points (X:=X)→b.Palette) (e:b.Cells) :
    b.rowSteps g c D tag e≤Fintype.card X+4*h+1 := by
  apply (intervals_cap _ _).trans;apply Nat.add_le_add_right
  exact (route_cap ..).trans (augmented_size b X)
theorem stop_cap (D m j:ℕ) (hj:j≤ProjectionAxis.intervals D m) :
    (if j=ProjectionAxis.intervals D m then m else j*(32*D))≤m := by
  split
  · exact le_rfl
  next h =>
    have lt:j<max 1 (m/(32*D)):=lt_of_le_of_ne hj h
    rcases lt_max_iff.mp lt with H | H
    · have h0:j=0:=by omega
      simp [h0]
    exact (Nat.mul_le_mul_right _ H.le).trans (Nat.div_mul_le_self ..)
theorem site_trip_cap (b:Shape h) (g:Adj X) (c:b.Clues X) (r D:ℕ) (tag:b.Points (X:=X)→b.Palette) (e:b.Cells)
    (j:Fin (ProjectionAxis.intervals D (b.routeLength g c r tag e)+1)) :
    let m:=b.routeLength g c r tag e
    (if j.val=ProjectionAxis.intervals D m then m else j.val*(32*D))≤Fintype.card (b.Points (X:=X)) :=
  (stop_cap _ _ _ (Nat.le_of_lt_succ j.isLt)).trans (route_cap ..)
#print axioms ruler_cap
#print axioms site_trip_cap
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

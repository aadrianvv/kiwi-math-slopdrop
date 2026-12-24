import KiwiLean.R412.StarCharts
import KiwiLean.R412.ObservedRanges

/-!
# R412: the capped wall distances in the bumps

For a finite set of forbidden points the distance to the set is
capped at an arbitrary nonnegative height. An empty set has exactly
that height everywhere. The same primitive handles both taper terms,
including a level-zero carrier equal to the full space.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump

variable {X : Type*}

def wall (M : PseudoMetricSpace X) (F : Finset X) (H : ℝ) (x : X) :=
  if h : F.Nonempty then min H (F.inf' h (pdist M x)) else H

variable {M : PseudoMetricSpace X} {F : Finset X} {H t : ℝ} {x y : X}

theorem wall_le : wall M F H x ≤ H := by unfold wall; split; exact min_le_left ..; exact le_rfl

theorem wall_at (hy : y ∈ F) : wall M F H x ≤ pdist M x y := by
  rw [wall,dite_eq_left (show F.Nonempty from ⟨y,hy⟩)]
  exact (min_le_right _ _).trans (inf'_le _ hy)

theorem le_wall (ht : t ≤ H) (h : ∀ y ∈ F, t ≤ pdist M x y) : t ≤ wall M F H x := by
  unfold wall
  split
  · exact le_min ht (le_inf' _ _ h)
  · exact ht

theorem wall_nn (h : 0 ≤ H) : 0 ≤ wall M F H x :=
  le_wall h fun _ _ => pdist_nn ..

theorem wall_zero (h : 0 ≤ H) (hx : x ∈ F) : wall M F H x = 0 :=
  le_antisymm ((wall_at hx).trans (pdist_zero _ _).le) (wall_nn h)

theorem wall_lip (M : PseudoMetricSpace X) (F : Finset X) (H : ℝ) (x y : X) :
    |wall M F H x - wall M F H y| ≤ pdist M x y := by
  have hh (u v : X) : wall M F H u - wall M F H v ≤ pdist M u v := by
    rw [sub_le_comm]
    apply le_wall ((sub_le_self _ (pdist_nn ..)).trans wall_le)
    intro z hz
    exact sub_le_iff_le_add'.mpr ((wall_at hz).trans (pdist_tri M u v z))
  exact abs_sub_le_iff.mpr ⟨hh x y,by rw [pdist_sym]; exact hh y x⟩

theorem wall_full (h : ∀ y ∈ F, H ≤ pdist M x y) : wall M F H x = H :=
  le_antisymm wall_le (le_wall le_rfl h)

end KiwiLean.R412.Bump

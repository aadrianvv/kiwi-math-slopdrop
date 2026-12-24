import KiwiLean.R412.NetEdge
import Mathlib.Data.Fintype.Option

/-!
# R412: the directional pseudometric η

The maximum includes the normalized sum on each net, even if an
individual net contains no sites. A charge may be extracted from
a pair of points in any observed finite set, and graph-edge bounds
may be checked on the actual inputs of the two nets.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.Net
open Threshold

variable {X J H : Type*} [Fintype J] [Fintype H] (N : Net X J)

def coord : Option J → X → ℝ
  | none => N.gamma
  | some j => N.beta j

def peak (x y : X) := univ.sup' univ_nonempty fun i => |N.coord i x - N.coord i y|

theorem peak_bound (x y : X) (i : Option J) :
    |N.coord i x - N.coord i y| ≤ N.peak x y :=
  le_sup' (fun k => |N.coord k x - N.coord k y|) (mem_univ i)

theorem peak_le {x y : X} {t : ℝ} : N.peak x y ≤ t ↔ N.direct x y t := by
  constructor
  · intro h
    exact ⟨(N.peak_bound x y none).trans h,fun j => (N.peak_bound x y (some j)).trans h⟩
  · intro h
    apply sup'_le
    rintro (_|i) _
    · exact h.1
    · exact h.2 i

@[simp] theorem peak_self (x : X) : N.peak x x = 0 := by
  apply le_antisymm
  · exact N.peak_le.mpr ⟨by simp,fun _ => by simp⟩
  · exact (abs_nonneg _).trans (N.peak_bound x x none)

theorem peak_comm (x y : X) : N.peak x y = N.peak y x := by
  have hh (u v : X) : N.peak u v ≤ N.peak v u := by
    refine sup'_le _ _ fun i _ => ?_
    rw [abs_sub_comm]
    exact N.peak_bound _ _ _
  exact le_antisymm (hh _ _) (hh _ _)

theorem peak_triangle (x y z : X) : N.peak x z ≤ N.peak x y + N.peak y z :=
  sup'_le _ _ fun i _ => (abs_sub_le _ (N.coord i y) _).trans
    (add_le_add (N.peak_bound _ _ i) (N.peak_bound _ _ i))

def Fires (S : Finset X) (R : ℝ) :=
  (∃ j, R ≤ oscillation S (N.beta j)) ∨ R ≤ oscillation S N.gamma

theorem peak_witness {x y : X} {S : Finset X} (hx : x ∈ S) (hy : y ∈ S) {R : ℝ}
    (h : R ≤ N.peak x y) : N.Fires S R := by
  obtain ⟨i,_,hi⟩ := univ.exists_mem_eq_sup' univ_nonempty
    (fun i => |N.coord i x - N.coord i y|)
  have hh := (h.trans hi.le).trans (abs_le_osc (N.coord i) hx hy)
  cases i with
  | none => exact Or.inr hh
  | some j => exact Or.inl ⟨j,hh⟩

variable (M : Net X H)

@[instance_reducible] def direction : PseudoMetricSpace X where
  dist x y := max (N.peak x y) (M.peak x y)
  dist_self x := by simp
  dist_comm x y := by rw [N.peak_comm x y,M.peak_comm x y]
  dist_triangle x y z := max_le
    ((N.peak_triangle x y z).trans (add_le_add (le_max_left ..) (le_max_left ..)))
    ((M.peak_triangle x y z).trans (add_le_add (le_max_right ..) (le_max_right ..)))

theorem direction_le {x y : X} {t : ℝ} :
    pdist (N.direction M) x y ≤ t ↔ N.direct x y t ∧ M.direct x y t := by
  change max (N.peak x y) (M.peak x y) ≤ t ↔ _
  rw [max_le_iff,N.peak_le,M.peak_le]

theorem direction_fires {x y : X} {S : Finset X} (hx : x ∈ S) (hy : y ∈ S) {R : ℝ}
    (h : R ≤ pdist (N.direction M) x y) : N.Fires S R ∨ M.Fires S R := by
  change R ≤ max (N.peak x y) (M.peak x y) at h
  exact (le_max_iff.mp h).imp (N.peak_witness hx hy) (M.peak_witness hx hy)

end KiwiLean.R412.Net

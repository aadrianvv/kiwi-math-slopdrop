import KiwiLean.R404.TriangularClockThreads
import KiwiLean.R398.Dec23ElementaryTileGeometry

/-!
# The clock's physical square and the single-site source

The target is the boundary of the actual square of side two at
mesh 1/R. This is not a max-coordinate box in the lattice basis.
Stopping at the first touching hexagon gives the same event as
reaching an exterior tile, including tangencies.
-/

namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
open MeasureTheory Set Real
open scoped Classical
noncomputable section

def square (z : ℂ) : ℝ := max |z.re| |z.im|

theorem square_continuous : Continuous square :=
  (Complex.continuous_re.abs).max (Complex.continuous_im.abs)

theorem square_le_norm (z : ℂ) : square z ≤ ‖z‖ :=
  max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)

theorem norm_le_square (z : ℂ) : ‖z‖ ≤ 2*square z := by
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (le_max_left _ _) (le_max_right _ _))

theorem square_scale {h : ℝ} (hh : 0 ≤ h) (z : ℂ) : square (h • z) = h*square z := by
  simp only [square,Complex.smul_re,Complex.smul_im,smul_eq_mul,abs_mul,abs_of_nonneg hh,
    mul_max_of_nonneg _ _ hh]

/-- Every tile hit by the boundary of the square in lattice units. -/
def rim (R : ℝ) : Set Site := {s | ∃ z ∈ tile s, square z = R}

/-- The equivalent unbounded target for the first-exit description. -/
def exterior (R : ℝ) : Set Site := {s | ∃ z ∈ tile s, R ≤ square z}

def diskExit (R : ℝ) : Set Site := {s | R ≤ euclideanRadius s}

/-- Unit-square boundary hit at mesh h. Scaling maps the whole closed
Voronoi cell, not just the point at its center. -/
def unitRim (h : ℝ) : Set Site := {s | ∃ z ∈ tile s, square (h • z) = 1}

def fourArm (R : ℝ) : ℝ := weight (unitRim R⁻¹)

theorem unitRim_eq {R : ℝ} (hp : 0 < R) : unitRim R⁻¹ = rim R := by
  ext s
  change (∃ z ∈ tile s, square (R⁻¹ • z) = 1) ↔ ∃ z ∈ tile s, square z = R
  simp only [square_scale (inv_nonneg.mpr hp.le),← div_eq_inv_mul,div_eq_iff hp.ne',one_mul]

private theorem tile_inside {s : Site} {z : ℂ} {R : ℝ}
    (zs : z ∈ tile s) (inside : square z ≤ R) (miss : s ∉ rim R) :
    ∀ w ∈ tile s, square w < R := by
  intro w ws
  by_contra! h
  have ivt := (tile_convex s).isPreconnected.intermediate_value zs ws
    square_continuous.continuousOn
  exact miss (ivt ⟨inside,h⟩)

theorem hit_rim {R : ℝ} {x y : Site} {V : Set Site} (near : square (center x) ≤ R)
    (w : Walk V x y) (far : y ∈ exterior R) :
    ∃ t ∈ rim R, Walk V x t := by
  by_contra none
  have go (y : Site) (path : Walk V x y) : ∀ z ∈ tile y, square z < R := by
    obtain ⟨mem,h⟩ := path
    induction h with
    | refl => exact tile_inside (center_tile _) near (fun bad => none ⟨x,bad,Walk.refl mem⟩)
    | @tail a b prev edge ih =>
      have shared := middle_tile edge.1
      have shared' : middle a b ∈ tile b := by
        rw [show middle a b = middle b a by unfold middle;rw [add_comm]]
        exact middle_tile (adjacent_symm edge.1)
      exact tile_inside shared' (ih _ shared).le
        (fun bad => none ⟨b,bad,⟨mem,prev.tail edge⟩⟩)
  obtain ⟨z,hz,h⟩ := far
  exact h.not_gt (go y w _ hz)

theorem rim_eq_exterior {R : ℝ} (hr : 1 ≤ R) :
    alternating (rim R) = alternating (exterior R) := by
  apply Subset.antisymm
  · apply alternating_mono
    rintro s ⟨z,hz,h⟩
    exact ⟨z,hz,h.ge⟩
  rintro ω ⟨A⟩
  refine ⟨⟨A.direction,A.ordered,A.first,A.region,A.disjoint,A.colored,?_⟩⟩
  intro i
  obtain ⟨t,ht,w⟩ := A.reaches i
  refine hit_rim ?_ w ht
  exact (square_le_norm _).trans ((center_norm _).trans_le ((neighbor_near _).trans hr))

theorem exterior_sandwich (R : ℝ) :
    diskExit (2*R) ⊆ exterior R ∧ exterior R ⊆ diskExit (R-1) := by
  constructor
  · intro s hs
    refine ⟨center s,center_tile s,?_⟩
    have le := norm_le_square (center s)
    rw [center_norm] at le
    linarith only [le,show 2*R ≤ euclideanRadius s from hs]
  rintro s ⟨z,hz,h⟩
  have tr := dist_triangle z (center s) 0
  rw [dist_zero_right,dist_zero_right,center_norm] at tr
  change R-1 ≤ euclideanRadius s
  linarith only [tr,tile_bound hz,h,square_le_norm z]

theorem alternating_unit {R : ℝ} (hr : 1 ≤ R) :
    alternating (unitRim R⁻¹) = alternating (exterior R) := by
  rw [unitRim_eq (zero_lt_one.trans_le hr),rim_eq_exterior hr]

theorem fourArm_eq {R : ℝ} (hr : 1 ≤ R) : fourArm R = weight (exterior R) := by
  unfold fourArm weight
  rw [alternating_unit hr]

theorem reads_unit {R : ℝ} (hr : 1 ≤ R) :
    ReadsColors ({z | euclideanRadius z < 2*R+2} \ {0}) (alternating (unitRim R⁻¹)) := by
  rw [alternating_unit hr]
  exact reads_alternating (by linarith only [hr]) (fun _ h => (exterior_sandwich R).1 h)

theorem measurable_unit {R : ℝ} (hr : 1 ≤ R) : MeasurableSet (alternating (unitRim R⁻¹)) :=
  (reads_unit hr).measurableSet ((finite_euclideanDisk _).subset sdiff_subset)

end
end KiwiLean.R404.Triangular.Clock

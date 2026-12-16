import KiwiLean.R404.TriangularEuclideanDisk
import Mathlib.Analysis.Complex.Schwarz

/-!
# Critical site arms in finite triangular-lattice domains

The lattice centers are the actual unit equilateral embedding. We take
the interior of the union of closed Voronoi tiles. Domain connectivity
and absence of holes use lattice paths; every complementary site must
have paths in the complement to arbitrarily large radii.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set MeasureTheory Metric
noncomputable section

def critical : Set.Icc (0:ℝ) 1 := ⟨1/2, by norm_num⟩

def Domain (U : Set Site) : Prop :=
  U.Finite ∧ 0 ∈ U ∧ (∀ x ∈ U, Walk U 0 x) ∧
  ∀ x ∉ U, ∀ R : ℝ, ∃ y, Walk Uᶜ x y ∧ R < euclideanRadius y

def BoundaryArm (U : Set Site) (ω : Config) : Prop :=
  ∃ x ∈ U, Walk (openSites ω ∩ U) 0 x ∧ ∃ y ∉ U, adjacent x y

def armProb (U : Set Site) := (siteLaw critical).real {ω | BoundaryArm U ω}

def asComplex (v : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨v 0,v 1⟩
def center (s : Site) : ℂ := asComplex (equilateral s)
def tile (s : Site) : Set ℂ := {z | ∀ q : Site, dist z (center s) ≤ dist z (center q)}
def tileRegion (U : Set Site) : Set ℂ := interior (⋃ s ∈ U, tile s)

/-- Extremal derivative definition of the conformal radius at zero. -/
def crad (D : Set ℂ) : ℝ :=
  sSup {r | ∃ f : ℂ → ℂ, f 0 = 0 ∧ DifferentiableOn ℂ f (ball 0 1) ∧
    MapsTo f (ball 0 1) D ∧ ‖deriv f 0‖ = r}

def radius (U : Set Site) := crad (tileRegion U)
def disk (r : ℝ) : Set Site := {s | euclideanRadius s ≤ r}
def diskProb (r : ℝ) := (siteLaw critical).real {ω | EuclideanArm r ω}

theorem asComplex_norm (v : EuclideanSpace ℝ (Fin 2)) : ‖asComplex v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  simp [asComplex,Real.norm_eq_abs,sq]

theorem asComplex_dist (v w : EuclideanSpace ℝ (Fin 2)) :
    dist (asComplex v) (asComplex w) = dist v w := by
  rw [dist_eq_norm,dist_eq_norm,← asComplex_norm]
  rfl

theorem center_norm (s : Site) : ‖center s‖ = euclideanRadius s := asComplex_norm _

theorem center_dist (s t : Site) : dist (center s) (center t) =
    dist (equilateral s) (equilateral t) := asComplex_dist _ _

theorem walk_reverse {U : Set Site} {x y : Site} (h : Walk U x y) : Walk U y x := by
  obtain ⟨hx,hxy⟩ := h
  induction hxy with
  | refl => exact Walk.refl hx
  | @tail z w _ edge ih =>
    exact ((Walk.refl edge.2).tail (adjacent_symm edge.1) ih.1).trans ih

theorem boundary_of_exit {U : Set Site} {ω : Config} (h0 : 0 ∈ U) {x : Site}
    (hx : x ∈ originCluster ω) (out : x ∉ U) : BoundaryArm U ω := by
  have stopped (z : Site) (w : Walk (openSites ω) 0 z) :
      BoundaryArm U ω ∨ Walk (openSites ω ∩ U) 0 z := by
    obtain ⟨o,h⟩ := w
    induction h with
    | refl => exact Or.inr (Walk.refl ⟨o,h0⟩)
    | @tail y t _ edge ih =>
      rcases ih with ok|prev
      · exact Or.inl ok
      by_cases yes : t ∈ U
      · exact Or.inr (prev.tail edge.1 ⟨edge.2,yes⟩)
      · exact Or.inl ⟨y,prev.target_mem.2,prev,t,yes,edge.1⟩
  exact (stopped x (mem_originCluster_iff_walk.mp hx)).resolve_right fun w => out w.target_mem.2

theorem boundary_mem {U : Set Site} {ω : Config} (h : BoundaryArm U ω) :
    ∃ x ∈ originCluster ω, x ∈ U ∧ ∃ y ∉ U, adjacent x y := by
  obtain ⟨x,hx,w,y,hy,adj⟩ := h
  exact ⟨x,mem_originCluster_iff_walk.mpr (w.mono inter_subset_left),hx,y,hy,adj⟩

end
end KiwiLean.R398.Arm

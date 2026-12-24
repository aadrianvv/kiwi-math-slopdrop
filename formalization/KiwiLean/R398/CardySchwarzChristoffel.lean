import KiwiLean.R398.CardySCHolder
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An equilateral comparison function for the two Cardy tests

The windows here have twice the radius used by the peeling argument,
so moving the marks to nearby boundary midpoints is allowed. All
analytic estimates are uniform. The fourth value uses the very same
cotangent ratio and beta integral as in the driving calculation.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def Window (z : Triple) : Prop := ‖z-Cardy.regular‖ ≤ 1/4 ∨ ‖z-skew‖ ≤ 1/4

structure Wide (z : Triple) : Prop where
  start : 1/2 ≤ z 0
  next : z 0 + 1/2 ≤ z 1
  last : z 1 + 1/2 ≤ z 2
  endpt : z 2 + 1/2 ≤ 2*π

variable {z : Triple}

theorem Window.wide (w : Window z) : Wide z := by
  have cmp {p : Triple} (h : ‖z-p‖ ≤ 1/4) (i : Fin 3) : |z i - p i| ≤ 1/4 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (z-p) i).trans h
  rcases w with r|r
  · have x : |z 0 - π/2| ≤ 1/4 := cmp r 0
    have y : |z 1 - π| ≤ 1/4 := cmp r 1
    have t : |z 2 - 3*π/2| ≤ 1/4 := cmp r 2
    rw [abs_le] at x y t
    constructor <;> linarith [Real.pi_gt_three]
  · have x : |z 0 - π/2| ≤ 1/4 := cmp r 0
    have y : |z 1 - π| ≤ 1/4 := cmp r 1
    have t : |z 2 - 4*π/3| ≤ 1/4 := cmp r 2
    rw [abs_le] at x y t
    constructor <;> linarith [Real.pi_gt_three]

theorem Wide.sep (w : Wide z) : Separated (z 0) (z 1) :=
  ⟨w.start,w.next,by linarith [w.last,w.endpt]⟩

theorem Wide.ordered (w : Wide z) : z 2 ∈ Ioo (z 1) (2*π) :=
  ⟨by linarith [w.last],by linarith [w.endpt]⟩

def Arc (z : Triple) (i : ℕ) (t : ℝ) : Prop :=
  (i = 1 ∧ t ∈ Icc (0:ℝ) (z 0)) ∨ (i = 2 ∧ t ∈ Icc (z 0) (z 1)) ∨
    (i = 0 ∧ t ∈ Icc (z 1) (2*π))

theorem arc_cover (z : Triple) {t : ℝ} (ht : t ∈ Icc 0 (2*π)) : ∃ i, Arc z i t := by
  rcases le_total t (z 0) with a|a
  · exact ⟨1,Or.inl ⟨rfl,ht.1,a⟩⟩
  rcases le_total t (z 1) with b|b
  · exact ⟨2,Or.inr (Or.inl ⟨rfl,a,b⟩)⟩
  exact ⟨0,Or.inr (Or.inr ⟨rfl,b,ht.2⟩)⟩

structure Solution (z : Triple) (F : ℂ → ℂ) : Prop where
  regular : DiffContOnCl ℂ F (ball 0 1)
  holder : ∀ x ∈ closedBall (0:ℂ) 1, ∀ y ∈ closedBall (0:ℂ) 1,
    dist (F x) (F y) ≤ holderConstant*(dist x y)^(1/3:ℝ)
  bounded : ∀ x ∈ closedBall (0:ℂ) 1, ‖F x‖ ≤ 1 + holderConstant
  vertex_A : F (direction 0) = τ
  vertex_B : F (direction (z 0)) = τ^2
  vertex_C : F (direction (z 1)) = 1
  vertex_D : F (direction (z 2)) = 1 + ↑(Phi z) * (τ-1)
  sides : ∀ (i : ℕ) (t : ℝ), Arc z i t → ∃ r : ℝ, F (direction t) = side i r

theorem Wide.solution (w : Wide z) : ∃ F, Solution z F := by
  obtain ⟨P,p⟩ := w.sep.primitive
  refine ⟨model (z 0) (z 1) P,p.model_regular,
    fun _ hx _ hy => p.model_holder w.sep hx hy,fun _ hx => p.model_bound w.sep hx,
    p.at_A w.sep,p.at_B w.sep,model_at_C _ _ _,p.match_phi w.sep w.ordered,?_⟩
  rintro i t (⟨rfl,a⟩|⟨rfl,a⟩|⟨rfl,a⟩)
  · exact p.first_side w.sep a
  · exact p.second_side w.sep a
  · exact p.third_side w.sep a

theorem schwarz_christoffel (h : Window z) : ∃ F, Solution z F := h.wide.solution

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC

import KiwiLean.R398.CardyGridDensity

/-!
# The discrete interior inputs and their primitive

Only the four-edge parallelogram sum is needed. It follows by adding
the two oriented three-edge identities; the interior modulus refers
to values of F on genuine midpoints of adjacent lattice faces.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def horizontal (F : ℂ → ℂ) (p : Site) := F (middle p (p+east))
def verticalForm (F : ℂ → ℂ) (p : Site) := sixty * F (middle p (p+north))

def ClosedForm (V : Set Site) (F : ℂ → ℂ) : Prop :=
  ∀ x, complete V x → curl (horizontal F) (verticalForm F) x = 0

def InteriorControl (V : Set Site) (F : ℂ → ℂ) (ξ K : ℝ) : Prop :=
  ∀ l d : ℝ, 2 ≤ l → 10*l ≤ d → ∀ w : ℂ, ball w d ⊆ tileRegion V →
    ∀ u v : ℂ, InteriorMid V u → InteriorMid V v → dist u w ≤ l → dist v w ≤ l →
      ‖F u-F v‖ ≤ K*(l/d)^ξ

def Inc (F : ℂ → ℂ) (P : Site → ℂ) (x y : Site) : Prop :=
  P y-P x = (center y-center x)*F (middle x y)

abbrev Integrates (V : Set Site) (F : ℂ → ℂ) (P : Site → ℂ) :=
  Potential V (horizontal F) (verticalForm F) P

variable {V : Set Site} {F : ℂ → ℂ} {P : Site → ℂ} {x y : Site}

theorem Inc.symm (e : Inc F P x y) : Inc F P y x := by
  rw [Inc,middle_swap]
  unfold Inc at e
  linear_combination -e

theorem Integrates.east (p : Integrates V F P) (hx : x ∈ V) (hy : x+east ∈ V) :
    Inc F P x (x+east) := by
  rw [Inc,p.east_step x hx hy,horizontal,center_add,east_center,add_sub_cancel_left,one_mul]

theorem Integrates.north (p : Integrates V F P) (hx : x ∈ V) (hy : x+north ∈ V) :
    Inc F P x (x+north) := by
  rw [Inc,p.north_step x hx hy,verticalForm,center_add,north_center,add_sub_cancel_left]

theorem Integrates.edges (p : Integrates V F P) {f : Face} (h : f.Internal V) :
    Inc F P f.p f.eastEnd ∧ Inc F P f.p f.northEnd := by
  obtain ⟨a,b,c⟩ := h
  unfold Face.eastEnd at b ⊢
  unfold Face.northEnd at c ⊢
  split_ifs at b c ⊢
  · exact ⟨p.east a b,p.north a c⟩
  · have x := p.east b (by rw [sub_add_cancel];exact a)
    have y := p.north c (by rw [sub_add_cancel];exact a)
    rw [sub_add_cancel] at x y
    exact ⟨x.symm,y.symm⟩

theorem Integrates.slope (p : Integrates V F P) {f : Face} (h : f.Internal V)
    {ε : ℝ} (le : ‖F (middle f.p f.northEnd)-F (middle f.p f.eastEnd)‖ ≤ ε) :
    ‖antiSlope (f.gradient P)‖ ≤ 5*ε := by
  obtain ⟨a,b⟩ := p.edges h
  unfold Inc at a b
  rw [f.leg₁] at a
  rw [f.leg₂] at b
  have ep := (norm_nonneg _).trans le
  have cmp := wirtinger_equilateral (f.gradient P) (slope := F (middle f.p f.eastEnd))
    (ε := ε) f.σ_norm (by rw [f.slope₁,a,mul_comm,sub_self,norm_zero];exact ep) (by
      rw [f.slope₂,b,mul_comm (F _),← mul_sub,norm_mul,norm_mul,f.σ_norm,sixty_norm,
        one_mul,one_mul]
      exact le)
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans cmp

theorem ClosedForm.integrate (h : ClosedForm V F) (dom : Domain V) : ∃ P, Integrates V F P :=
  primitive dom h

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid

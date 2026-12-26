import KiwiLean.R404.DriveDistribution

/-! Approximation of arbitrary unit-interval observables by
bounded continuous tests at points where their local oscillation
is controlled. The original observable need not be measurable. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open BoundedContinuousFunction

theorem smooth_test {X : Type*} [MetricSpace X] {δ : ℝ} (dp : 0 < δ)
    (u : X → ℝ) (bound : ∀ x, u x ∈ Icc (0:ℝ) 1) :
    ∃ g : X →ᵇ ℝ, (∀ x, g x ∈ Icc (0:ℝ) 1) ∧
      ∀ (x : X) (v h : ℝ), 0 ≤ v →
        (∀ y : X, dist y x ≤ δ → |u y-v| ≤ h) → |g x-v| ≤ h := by
  let f (x y : X) := u y - dist y x / δ
  let g (x : X) := sSup (Set.range (f x))
  have top (x : X) : (1:ℝ) ∈ upperBounds (Set.range (f x)) := by
    rintro _ ⟨y,rfl⟩
    exact (sub_le_self _ (by positivity)).trans (bound y).2
  have bdd (x) : BddAbove (Set.range (f x)) := ⟨_,top x⟩
  have atPoint (x y : X) : f x y ≤ g x := le_csSup (bdd x) (mem_range_self _)
  have lower (x) : u x ≤ g x := by simpa [f] using atPoint x x
  have unit (x) : g x ∈ Icc (0:ℝ) 1 :=
    ⟨(bound x).1.trans (lower x),csSup_le ⟨_,mem_range_self x⟩ (top x)⟩
  have cmp (x y : X) : g x ≤ g y + dist x y / δ := by
    apply csSup_le ⟨_,mem_range_self x⟩
    rintro _ ⟨z,rfl⟩
    have d := div_le_div_of_nonneg_right (dist_triangle z x y) dp.le
    rw [add_div] at d
    have a := atPoint y z
    unfold f at a ⊢
    linarith only [a,d]
  have lip : LipschitzWith ⟨1/δ,by positivity⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    change |g x - g y| ≤ (1/δ)*dist x y
    rw [one_div,inv_mul_eq_div]
    have a := cmp y x
    rw [dist_comm] at a
    exact abs_le.mpr ⟨by linarith only [a],by linarith only [cmp x y]⟩
  have diameter (x y : X) : dist (g x) (g y) ≤ 1 := by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [(unit x).1,(unit x).2,(unit y).1,(unit y).2]
  refine ⟨mkOfBound ⟨g,lip.continuous⟩ 1 diameter,unit,?_⟩
  intro x v h vp near
  have base := near x (by simpa using dp.le)
  have hp := (abs_nonneg _).trans base
  change |g x - v| ≤ h
  apply abs_le.mpr
  refine ⟨by linarith only [(abs_le.mp base).1,lower x],sub_le_iff_le_add.mpr ?_⟩
  apply csSup_le ⟨_,mem_range_self x⟩
  rintro _ ⟨y,rfl⟩
  unfold f
  rcases le_total (dist y x) δ with a|a
  · exact (sub_le_self _ (by positivity)).trans (sub_le_iff_le_add.mp (abs_le.mp (near y a)).2)
  linarith only [(bound y).2,(one_le_div dp).mpr a,vp,hp]

#print axioms smooth_test

end
end KiwiLean.R404.Triangular.Drive

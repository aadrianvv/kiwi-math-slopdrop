import KiwiLean.R404.DriveClock
import KiwiLean.R404.DriveIncrements

/-! Remove the deterministic allowance for overshoot. Conditional on the
field, the independent continuation now fills exactly the time after
the true terminal clock. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open WithLp ProbabilityTheory
variable {U : Set Site} {ε K A M b : ℝ} (P : Plan U ε K A M b)

def residual (ω : Config) (s t : ℝ) :=
  t - min t (time P ω U.ncard) - (s - min s (time P ω U.ncard))

theorem residual_nn {s t : ℝ} (st : s ≤ t) (ω : Config) : 0 ≤ residual P ω s t := by
  unfold residual
  rcases le_total t (time P ω U.ncard) with l | l
  · rw [min_eq_left l,min_eq_left (st.trans l)]
    linarith
  rw [min_eq_right l]
  rcases le_total s (time P ω U.ncard) with m|m
  · rw [min_eq_left m]
    linarith
  rw [min_eq_right m]
  linarith

theorem residual_error {s t : ℝ} (sp : 0 ≤ s) (st : s ≤ t) (ω : Config) :
    let x := t-s+2*mesh ε^2 - (used P ω t-used P ω s)
    residual P ω s t ≤ x ∧ x ≤ residual P ω s t + 4*mesh ε^2 := by
  obtain ⟨a,b⟩ := used_bounds P ω sp
  obtain ⟨c,d⟩ := used_bounds P ω (sp.trans st)
  unfold residual
  constructor <;> linarith

theorem root_error {x y u : ℝ} (up : 0 ≤ u) (yp : 0 ≤ y)
    (lo : y ≤ x) (hi : x ≤ y+4*u^2) :
    |Real.sqrt (6*y)-Real.sqrt (6*x)| ≤ 5*u := by
  have p := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left lo (by norm_num : (0:ℝ) ≤ 6))
  rw [abs_of_nonpos (sub_nonpos.mpr p)]
  have l := Real.sq_sqrt (show 0 ≤ 6*y by positivity)
  have f := yp.trans lo
  have r := Real.sq_sqrt (show 0 ≤ 6*x by positivity)
  have q := mul_nonneg (Real.sqrt_nonneg (6*y))
    (sub_nonneg.mpr (show Real.sqrt (6*y) ≤ Real.sqrt (6*x) from p))
  nlinarith [sq_nonneg u]

variable {ι : Type} [Fintype ι]

def continued (s t : ι → ℝ) (p : Config × (ι → ℝ)) : EuclideanSpace ℝ ι :=
  toLp 2 fun i => driver P p.1 (t i) - driver P p.1 (s i) +
    Real.sqrt (6*residual P p.1 (s i) (t i)) * p.2 i

def padded (T : ℝ) (s t : ι → ℝ) :=
  jointly (fun i => sample P T (window P (s i) (t i))) (fun i => t i - s i + 2*mesh ε^2)

omit [Fintype ι] in
theorem padding {T : ℝ} {s t : ι → ℝ} (i : ι) (sp : 0 ≤ s i)
    (st : s i ≤ t i) (tt : t i ≤ T) (p : Config × (ι → ℝ)) :
    |continued P s t p i - padded P T s t p i| ≤ 5*mesh ε*|p.2 i| := by
  obtain ⟨lo,hi⟩ := residual_error P sp st p.1
  have bound := root_error (show 0 ≤ mesh ε by unfold mesh; positivity)
    (residual_nn P st p.1) lo hi
  simp only [continued,padded,jointly,completed,WithLp.ofLp_toLp,slice P st tt,
    add_sub_add_left_eq_sub,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right bound (abs_nonneg _)

#print axioms padding

end
end KiwiLean.R404.Triangular.Drive

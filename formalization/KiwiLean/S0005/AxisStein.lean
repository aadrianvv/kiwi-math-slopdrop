import KiwiLean.S0005.AxisSlice

/-! # Gaussian integration by parts on each coordinate of a radial lift -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open MeasureTheory ProbabilityTheory
set_option autoImplicit false

private theorem pull {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {u : X → Y} {f : Y → ℂ}
    (m : MeasurePreserving u μ ν) (h : Integrable f ν) : Integrable (f ∘ u) μ :=
  memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr h).comp_measurePreserving m)

theorem transfer {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {u : X → Y} {f : Y → ℂ}
    (m : MeasurePreserving u μ ν) (h : Integrable f ν) :
    (∫ y, f y ∂ν) = ∫ x, f (u x) ∂μ := by
  rw [← m.map_eq] at h ⊢
  exact integral_map m.measurable.aemeasurable h.aestronglyMeasurable

variable {d : ℕ}

theorem stein (hd : 2 ≤ d) (j : Fin d) (e z : Space d) (i : Mode) {r : ℝ} (hr : 0 < r)
    (hf : Integrable (fun v => first e i (basis j) (z + r • v)) (normal d))
    (hg : Integrable (fun v => second e i (basis j) (z + r • v)) (normal d))
    (hx : Integrable (fun v : Space d => (v j:ℂ) * first e i (basis j) (z + r • v)) (normal d)) :
    (∫ v : Space d, (v j:ℂ) * first e i (basis j) (z + r • v) ∂normal d) =
      (r:ℂ) * ∫ v, second e i (basis j) (z + r • v) ∂normal d := by
  cases d with
  | zero => omega
  | succ n =>
    have mp := split j
    have f := pull mp hf
    have g := pull mp (hg.const_mul (r:ℂ))
    have h := pull mp hx
    rw [← integral_const_mul,transfer mp hx,transfer mp (hg.const_mul (r:ℂ))]
    simp only [Function.comp_def] at h g
    rw [integral_prod_symm _ h,integral_prod_symm _ g]
    apply integral_congr_ae
    filter_upwards [f.prod_left_ae,g.prod_left_ae,h.prod_left_ae,
      avoids (by omega) j z hr] with p a b c off
    simp only [Function.comp_def] at a
    simp only [center] at c ⊢
    apply KiwiLean.S0005.Heat.stein _ a b c
    intro x
    apply second_deriv e i (s := r) (v := basis j) (f := fun t => z + r • line j (t,p)) _ (off x)
    exact ((line_deriv j p x).const_smul r).const_add z

#print axioms stein
end KiwiLean.S0005.Axis.Polar

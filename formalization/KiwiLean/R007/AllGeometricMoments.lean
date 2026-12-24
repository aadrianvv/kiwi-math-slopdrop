import KiwiLean.R007.UniformWingMoments
/-! An all-orders uniform moment bound for the actual centered
Boltzmann letters: no lower bound on success probability. Scaling
by the physical mesh h converts geometric to a floor of a unit
exponential and bounds the kth absolute moment by k!+1. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal

theorem true_scaled_moments (h:ℝ) (hh:0<h) (k:ℕ) :
    let p:=expSuccess h hh
    Integrable (fun n=>|h*centeredGeo p n|^k) (geometricMeasure p) ∧
    (∫n,|h*centeredGeo p n|^k ∂geometricMeasure p)≤(k.factorial:ℝ)+1 := by
  intro p
  let F:=fun n=>|h*centeredGeo p n|^k
  let f:=rounded h
  have me:Measurable F:=measurable_of_countable _
  have S:Integrable (fun x:ℝ=>x^k) unitExp:=Integrable.of_integral_ne_zero
    (by rw [unitExp_pow_moment];exact_mod_cast k.factorial_ne_zero)
  have J:=S.add (integrable_const (1:ℝ))
  have U:∀ᵐx ∂unitExp,F (f x)≤x^k+1:=unitExp_nonnegative.mono fun _ hx=>(scaled_geom_abs_pow_bound h hh k hx).trans_eq (add_comm _ _)
  have I:Integrable (F∘f) unitExp:=J.mono' (me.comp (measurable_rounded h)).aestronglyMeasurable
    (U.mono fun x hx=>by change ‖F (f x)‖ ≤ x^k+1;rw [Real.norm_of_nonneg (show 0≤F (f x) from pow_nonneg (abs_nonneg _) _)];exact hx)
  change Integrable F (geometricMeasure p) ∧ (∫z,F z ∂geometricMeasure p)≤_
  constructor
  · rw [←rounded_unitExp_law h hh]
    exact (integrable_map_measure me.aestronglyMeasurable (measurable_rounded h).aemeasurable).mpr I
  · exact (uniform_scaled_geom_moment h hh k).trans_eq (add_comm _ _)
#print axioms true_scaled_moments
end KiwiLean.R007.BlockFourier

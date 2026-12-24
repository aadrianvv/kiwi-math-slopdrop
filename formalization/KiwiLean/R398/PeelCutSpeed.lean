import KiwiLean.R398.PeelCutArea

/-!
# An energy slice bounds the diameter of every untruncated subarc

It suffices to integrate the elementary inequality
2 τ |F'| ≤ |F'|² + τ² on an angular interval shorter than one turn.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Crosscut
open MeasureTheory

theorem point_deriv (x y : ℝ) : HasDerivAt (point x) Complex.I y := by
  have eq : point x = (fun t : ℝ => (x:ℂ)+t*Complex.I) := funext (point_eq x)
  rw [eq]
  simpa only [Complex.ofReal_one,one_mul,id_eq] using
    ((hasDerivAt_id' y).ofReal_comp.mul_const Complex.I).const_add (x:ℂ)

theorem speed {F : ℂ → ℂ} {S : Set ℂ} (op : IsOpen S) (diff : DifferentiableOn ℂ F S)
    {x τ : ℝ} (tp : 0 < τ) (int : Integrable (fun y => energy F S (point x y)) volume)
    (bound : (∫ y : ℝ, energy F S (point x y)) ≤ τ^2)
    {a b : ℝ} (le : a ≤ b) (short : b-a ≤ 2*π) (arc : MapsTo (point x) (Icc a b) S) :
    dist (F (point x b)) (F (point x a)) ≤ 5*τ := by
  let v := fun t => Complex.I * deriv F (point x t)
  let e := fun t => energy F S (point x t)
  have dp : ∀ t ∈ uIcc a b, HasDerivAt (F ∘ point x) (v t) t := by
    rw [uIcc_of_le le]
    intro t ht
    exact (diff.differentiableAt (op.mem_nhds (arc ht))).hasDerivAt.scomp t (point_deriv x t)
  have iv : IntervalIntegrable v volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le le]
    exact ((diff.deriv op).continuousOn.comp
      (fun t _ => (point_deriv x t).continuousAt.continuousWithinAt) arc).const_mul Complex.I
  have ie : IntervalIntegrable e volume a b := int.intervalIntegrable
  have cmp : (∫ t in a..b, 2*τ*‖v t‖) ≤ ∫ t in a..b, e t + τ^2 := by
    apply intervalIntegral.integral_mono_on le (iv.norm.const_mul _) (ie.add intervalIntegrable_const)
    intro t ht
    rw [show e t = ‖deriv F (point x t)‖^2 from indicator_of_mem (arc ht) _]
    dsimp only [v]
    rw [norm_mul,Complex.norm_I,one_mul]
    linarith only [sq_nonneg (‖deriv F (point x t)‖-τ)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ie intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul] at cmp
  have en : (∫ t in a..b, e t) ≤ τ^2 := by
    rw [intervalIntegral.integral_of_le le]
    exact (setIntegral_le_integral int
      (Eventually.of_forall fun _ => energy_nonneg _ _ _)).trans bound
  have length := mul_le_mul_of_nonneg_right
    (show b-a ≤ 8 by linarith only [short,pi_le_four]) (sq_nonneg τ)
  have norm := intervalIntegral.norm_integral_le_integral_norm (f := v) (μ := volume) le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dp iv,Function.comp_apply,Function.comp_apply] at norm
  rw [dist_eq_norm]
  refine norm.trans (le_of_mul_le_mul_left ?_ (show 0 < 2*τ by positivity))
  linarith only [cmp,en,length,sq_nonneg τ]

theorem short_arc {F : ℂ → ℂ} {S : Set ℂ} (op : IsOpen S) (diff : DifferentiableOn ℂ F S)
    {x τ : ℝ} (tp : 0 < τ) (int : Integrable (fun y => energy F S (point x y)) volume)
    (bound : (∫ y : ℝ, energy F S (point x y)) ≤ τ^2)
    {a b : ℝ} (short : |b-a| ≤ 2*π) (arc : MapsTo (point x) (uIcc a b) S) :
    dist (F (point x b)) (F (point x a)) ≤ 5*τ := by
  rcases le_total a b with le|le
  · rw [uIcc_of_le le] at arc
    exact speed op diff tp int bound le (abs_le.mp short).2 arc
  · rw [uIcc_of_ge le] at arc
    rw [dist_comm]
    exact speed op diff tp int bound le (by linarith only [(abs_le.mp short).1]) arc


end Crosscut
end
end KiwiLean.R398.Arm.Transform.Stop.Peel

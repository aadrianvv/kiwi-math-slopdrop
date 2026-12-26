import KiwiLean.S0003.GreenDistortion
import KiwiLean.S0003.IntegratedGreen

/-! Local Newtonian energies and interactions between groups.
The only kernel estimates here are pointwise ones from (1).
The distance ratios are required almost everywhere, so finite-energy
test laws may be supported on the boundary of the target. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open MeasureTheory Set Real

variable {ι X M : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [PseudoMetricSpace M]
    {Ω : ι → Type*} {law : ∀ i, Ω i → Measure X}
    [∀ i w, IsProbabilityMeasure (law i w)]
    {C : ι → ℝ} {β : ℕ} {D κ A H : ℝ} {K : M → M → ℝ}

def newton (β : ℕ) (κ : ℝ) (_i : ι) (z : X × X) :=
  1 / (κ * dist z.1 z.2 ^ β)

def transported (K : M → M → ℝ) (chart : ι → X → M) (i j : ι) (z : X × X) :=
  K (chart i z.1) (chart j z.2)

def transport (chart : ι → X → M) (kp : 0 < κ)
    (dp : 0 < D) (small : D ≤ 1) (hp : 0 ≤ A) (scale : A*D ≤ 1)
    (diag : loss β * A ≤ H) (off : A * (1+2^β) ≤ H)
    (positive : ∀ i, 0 < C i)
    (minimize : ∀ i, IsGLB (range (energy law (newton β κ) i)) (1/C i))
    (I : ∀ i w, Integrable (newton β κ i) ((law i w).prod (law i w)))
    (meas : ∀ i w, AEStronglyMeasurable (transported K chart i i)
      ((law i w).prod (law i w)))
    (near : ∀ x y, 0 < dist x y → dist x y ≤ D →
      |K x y * (κ*dist x y^β) - 1| ≤ A * dist x y)
    (far : ∀ x y, 0 < dist x y → |K x y| ≤ A*(1+1/dist x y^β))
    (localChart : ∀ i w, ∀ᵐ z ∂(law i w).prod (law i w),
      let a := dist (chart i z.1) (chart i z.2)
      0 < dist z.1 z.2 ∧ 0 < a ∧ a ≤ D ∧ |dist z.1 z.2 / a - 1| ≤ A*D)
    (apart : ∀ i j, i ≠ j → ∀ v w, ∀ᵐ z ∂(law i v).prod (law j w),
      D/2 ≤ dist (chart i z.1) (chart j z.2)) :
    Comparison Ω C (matrix law (transported K chart)) (H*D) (H/D^β) := by
  refine integrated positive minimize I meas ?_ ?_
  · intro i w
    filter_upwards [localChart i w] with z hz
    obtain ⟨tp,ap,a,h⟩ := hz
    have B := (near _ _ ap a).trans (mul_le_mul_of_nonneg_left a hp)
    apply (local_kernel ap tp kp scale h B).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right diag dp.le
  intro i j hij v w
  filter_upwards [apart i j hij v w] with z hz
  have B := far _ _ ((half_pos dp).trans_le hz)
  exact (cross_kernel dp small hp hz B).trans
    (div_le_div_of_nonneg_right off (by positivity))

#print axioms transport
end KiwiLean.S0003.Green

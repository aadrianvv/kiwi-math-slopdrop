import KiwiLean.S0003.NewtonMinimum

/-! A chart criterion for the Green-kernel comparison. It assumes
the Euclidean capacity of each reference set, with no minimizer
or finite-energy integrability hypothesis on the comparison. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Newton
open Set Filter Real MeasureTheory Arrangement Green
open scoped ENNReal

variable {ι M : Type*} [PseudoMetricSpace M] {d : ℕ}
    {sets : ι → Set (Space d)} {b : ι → ℝ} {D κ A H : ℝ} {K : M → M → ℝ}

lemma pair_inside_ae {S T : Set (Space d)} (v : Trial S) (w : Trial T) :
    ∀ᵐ z ∂v.μ.prod w.μ, z.1 ∈ S ∧ z.2 ∈ T := by
  exact ((Measure.quasiMeasurePreserving_fst (ν := w.μ)).ae v.inside).and
    ((Measure.quasiMeasurePreserving_snd (μ := v.μ)).ae w.inside)

def chart_comparison (hd : 3 ≤ d) (chart : ι → Space d → M) (kp : 0 < κ)
    (dp : 0 < D) (small : D ≤ 1) (hp : 0 ≤ A) (scale : A*D ≤ 1)
    (diag : loss (d-2) * A ≤ H) (off : A * (1+2^(d-2)) ≤ H)
    (positive : ∀ i, 0 < b i)
    (cap : ∀ i, Newton.capacity (sets i) = ENNReal.ofReal (b i))
    (meas : ∀ i, Measurable (transported K chart i i))
    (near : ∀ x y, 0 < dist x y → dist x y ≤ D →
      |K x y * (κ*dist x y^(d-2)) - 1| ≤ A * dist x y)
    (far : ∀ x y, 0 < dist x y → |K x y| ≤ A*(1+1/dist x y^(d-2)))
    (localChart : ∀ i, ∀ x ∈ sets i, ∀ y ∈ sets i, 0 < dist x y →
      let a := dist (chart i x) (chart i y)
      0 < a ∧ a ≤ D ∧ |dist x y / a - 1| ≤ A*D)
    (apart : ∀ i j, i ≠ j → ∀ x ∈ sets i, ∀ y ∈ sets j, D/2 ≤ dist (chart i x) (chart j y)) :
    Comparison (fun i => Trial (sets i)) (fun i => κ*b i)
      (matrix (trials sets) (transported K chart)) (H*D) (H/D^(d-2)) := by
  refine transport chart kp dp small hp scale diag off (fun i => mul_pos kp (positive i))
    (fun i => trial_minimum sets hd i (positive i) kp (cap i))
    (fun i w => (local_price hd w.finite i κ).1)
    (fun i _ => (meas i).aestronglyMeasurable) near far ?_ ?_
  · intro i w
    filter_upwards [pair_inside_ae w w,diffuse hd w.finite] with z h p
    exact ⟨p,localChart i z.1 h.1 z.2 h.2 p⟩
  intro i j hij v w
  filter_upwards [pair_inside_ae v w] with z h
  exact apart i j hij _ h.1 _ h.2

#print axioms chart_comparison
end KiwiLean.S0003.Newton

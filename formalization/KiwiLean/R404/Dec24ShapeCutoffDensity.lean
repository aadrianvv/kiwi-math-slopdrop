import KiwiLean.R404.TriangularSpatialMomentLimit
import Mathlib.MeasureTheory.Function.Floor

/-! R404 / K1613, §3: one a.e. limiting multipoint density handles
every spatial order and every bounded continuous test of the marks,
including signed non-product tests and tests concentrating near the
diagonal. The rounding is exact before integration; there is no prior
on a weak limit for marked/cluster-area measures. -/
noncomputable section
open Set Filter MeasureTheory Function
open scoped ENNReal NNReal Classical Real BigOperators Topology BoundedContinuousFunction
namespace KiwiLean.R404.Triangular

theorem measurable_roundedCoordinates (R : ℝ) : Measurable (roundedCoordinates R) := by
  have hf : Measurable (latticeFloorSite R) :=
    ((measurable_const.mul measurable_fst).floor).prodMk ((measurable_const.mul measurable_snd).floor)
  exact (measurable_of_countable (fun x : Site => R⁻¹ • latticeCoordinates x)).comp hf

theorem cutoffDensity_all_marked_tests {σ : Type*}
    (p : σ → ℝ → Set.Icc (0:ℝ) 1) {K A : ℝ} (hA : 0 ≤ A) {m : ℕ} (hm : 0 < m)
    (hArm : ∀ j, ∀ᶠ R : ℝ in atTop,
      ∀ L : ℕ, 0 < L → (L:ℝ) ≤ (euclideanCutoffBoxScale K*R)/2 →
        (siteLaw (p j R)).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ A*(L:ℝ)^(-armExponent))
    (hPoint : ∀ y : Fin m → ℝ×ℝ, spatialInterior K y → ∃ l : ℝ, ∀ j,
      Tendsto (fun R : ℝ => scaledCutoffMass (p j R) R K (Fin.cons 0
        (fun i => latticeFloorSite R (y i)))) atTop (𝓝 l)) :

    ∃ f : (Fin m → ℝ×ℝ) → ℝ, ∀ (φ : (Fin m → ℝ×ℝ) →ᵇ ℝ) (j : σ),
      Tendsto (fun R : ℝ => ∫ y, φ (fun i => roundedCoordinates R (y i)) *
        euclideanCutoffDensity (p j R) R K m y) atTop (𝓝 (∫ y, φ y * f y)) := by
  let B : ℕ := ⌈euclideanCutoffBoxScale K+1⌉₊
  let f (y : Fin m → ℝ×ℝ) : ℝ :=
    if h : spatialInterior K y then (hPoint y h).choose else 0
  have hB : euclideanCutoffBoxScale K+1 ≤ (B:ℝ) := Nat.le_ceil _
  have hF (y : Fin m → ℝ×ℝ) (h : spatialInterior K y) : f y = (hPoint y h).choose :=
    dite_eq_left h
  have hLim (j : σ) : ∀ᵐ y : Fin m → ℝ×ℝ ∂volume,
      Tendsto (fun R : ℝ => euclideanCutoffDensity (p j R) R K m y) atTop (𝓝 (f y)) := by
    filter_upwards [ae_anchoredCoordinates_injective m,ae_tuple_equilateralNorm_ne K m] with y hi hn
    by_cases h : spatialInterior K y
    · rw [hF y h]
      refine ((hPoint y h).choose_spec j).congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
      exact (euclideanCutoffDensity_eq_floor (p j R) hR K m y).symm
    · have hnot : ¬ ∀ i, ‖equilateralCoordinates (y i)‖ < K := fun h' => h ⟨hi,h'⟩
      obtain ⟨i,hi'⟩ := not_forall.mp hnot
      have hGreater : K < ‖equilateralCoordinates (y i)‖ :=
        lt_of_le_of_ne (le_of_not_gt hi') (Ne.symm (hn i))
      rw [show f y = 0 by exact dite_eq_right h]
      exact tendsto_const_nhds.congr' ((eventually_cutoffDensity_zero_of_outside (p j) hGreater).mono
        fun _ hR => hR.symm)
  refine ⟨f,?_⟩
  intro φ j
  have hDom : ∀ᶠ R : ℝ in atTop, ∀ᵐ y : Fin m → ℝ×ℝ ∂volume,
      ‖euclideanCutoffDensity (p j R) R K m y‖ ≤
        continuumNeighborMajorant B (euclideanCutoffMajorantConst A) y := by
    filter_upwards [eventually_ge_atTop (1:ℝ),hArm j] with R hR h
    filter_upwards [ae_anchoredCoordinates_injective m] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (euclideanCutoffDensity_nonneg (p j R) (by linarith only [hR]) K m y)]
    exact euclideanCutoffDensity_le_majorant (p j R) hR hm hB hA h hy
  let Bf (y : Fin m → ℝ × ℝ) := ‖φ‖ * continuumNeighborMajorant B (euclideanCutoffMajorantConst A) y
  have me (R : ℝ) : Measurable (fun y : Fin m → ℝ × ℝ => φ (fun i => roundedCoordinates R (y i)) *
      euclideanCutoffDensity (p j R) R K m y) :=
    (φ.continuous.measurable.comp (Measurable.of_eval fun i =>
      (measurable_roundedCoordinates R).comp (measurable_pi_apply i))).mul
        (measurable_euclideanCutoffDensity (p j R) R K m)
  apply tendsto_integral_filter_of_dominated_convergence Bf
    (Eventually.of_forall fun R => (me R).aestronglyMeasurable) _
    ((integrable_continuumNeighborMajorant B (euclideanCutoffMajorantConst A)).const_mul ‖φ‖)
  · filter_upwards [hLim j] with y hy
    exact (φ.continuous.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i => tendsto_roundedCoordinates (y i))).mul hy
  · filter_upwards [hDom] with R hR
    filter_upwards [hR] with y hy
    rw [norm_mul]
    exact mul_le_mul (φ.norm_coe_le_norm _) hy (norm_nonneg _) (norm_nonneg _)

theorem weighted_cell_integral_eq (p : Set.Icc (0:ℝ) 1) {R : ℝ} (rp : 0 < R)
    (K : ℝ) (m : ℕ) (φ : (Fin m → ℝ × ℝ) →ᵇ ℝ) :
    (∫ y, φ (fun i => roundedCoordinates R (y i)) * euclideanCutoffDensity p R K m y) =
      (R⁻¹)^(2*m) * ∑ x : Fin m → latticeBox (euclideanCutoffBoxScale K*R),
        φ (fun i => R⁻¹ • latticeCoordinates (x i).val) *
          scaledCutoffMass p R K (Fin.cons 0 (fun i => (x i).val)) := by
  let L := euclideanCutoffBoxScale K * R
  let W (x : Fin m → Site) := φ (fun i => R⁻¹ • latticeCoordinates (x i)) *
    scaledCutoffMass p R K (Fin.cons 0 x)
  rw [← integral_latticeTupleStep_eq rp L m W]
  apply integral_congr_ae
  filter_upwards with y
  rw [euclideanCutoffDensity,latticeTupleStep_eq_floor rp,latticeTupleStep_eq_floor rp]
  split_ifs with h
  · rfl
  · exact mul_zero _

#print axioms cutoffDensity_all_marked_tests
#print axioms weighted_cell_integral_eq
end KiwiLean.R404.Triangular

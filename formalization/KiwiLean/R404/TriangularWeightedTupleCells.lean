import KiwiLean.R404.TriangularVolumeSpatialCells

/-! A finite weighted sum may be turned into its exact half-open cell
step function. This helper is independent of the weight, so both the
cutoff probabilities and the finite nearest-neighbor graph kernels use
the same measure calculation. -/

noncomputable section

open Set MeasureTheory Finset
open scoped ENNReal Classical Real BigOperators

namespace KiwiLean.R404.Triangular

def latticeTupleStep (R L : ℝ) (m : ℕ) (weight : (Fin m → Site) → ℝ)
    (y : Fin m → ℝ × ℝ) : ℝ :=
  ∑ x : Fin m → latticeBox L,
    (latticeTupleCell R fun i => (x i).val).indicator (fun _ => weight fun i => (x i).val) y

theorem measurable_latticeTupleStep (R L : ℝ) (m : ℕ) (weight : (Fin m → Site) → ℝ) :
    Measurable (latticeTupleStep R L m weight) := by
  unfold latticeTupleStep
  exact Finset.measurable_sum _ fun x _ => measurable_const.indicator (measurableSet_latticeTupleCell _ _)

theorem latticeTupleStep_nonneg (R L : ℝ) (m : ℕ) (weight : (Fin m → Site) → ℝ)
    (hw : ∀ x, 0 ≤ weight x) (y : Fin m → ℝ × ℝ) :
    0 ≤ latticeTupleStep R L m weight y := by
  unfold latticeTupleStep
  exact Finset.sum_nonneg fun x _ => indicator_nonneg (fun _ _ => hw _) y

theorem latticeTupleStep_eq_floor {R : ℝ} (hR : 0 < R) (L : ℝ) (m : ℕ)
    (weight : (Fin m → Site) → ℝ) (y : Fin m → ℝ × ℝ) :
    latticeTupleStep R L m weight y =
      if ∀ i, latticeFloorSite R (y i) ∈ latticeBox L
      then weight (fun i => latticeFloorSite R (y i)) else 0 := by
  unfold latticeTupleStep
  by_cases h : ∀ i, latticeFloorSite R (y i) ∈ latticeBox L
  · let x : Fin m → latticeBox L := fun i => ⟨latticeFloorSite R (y i),h i⟩
    rw [ite_eq_left h,Finset.sum_eq_single x]
    · have h' : y ∈ latticeTupleCell R (fun i => (x i).val) :=
        (mem_latticeTupleCell_iff hR _ _).mpr rfl
      rw [indicator_of_mem h']
    · intro z _ hne
      refine indicator_of_notMem (fun hz => hne (funext fun i => Subtype.ext ?_)) _
      exact (congrFun ((mem_latticeTupleCell_iff hR _ _).mp hz) i).symm
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro x _
    refine indicator_of_notMem (fun hx => h (fun i => ?_)) _
    rw [congrFun ((mem_latticeTupleCell_iff hR _ _).mp hx) i]
    exact (x i).property

private theorem latticeTupleCell_ne_top {R : ℝ} (hR : 0 < R) {m : ℕ}
    (x : Fin m → Site) :
    (volume : Measure (Fin m → ℝ × ℝ)) (latticeTupleCell R x) ≠ ⊤ := by
  intro hInf
  have hh := measureReal_latticeTupleCell hR x
  rw [measureReal_def,hInf,ENNReal.toReal_top] at hh
  have hpos : 0 < (R⁻¹)^(2*m) := by positivity
  linarith

theorem integrable_latticeTupleStep {R : ℝ} (hR : 0 < R) (L : ℝ) (m : ℕ)
    (weight : (Fin m → Site) → ℝ) :
    Integrable (latticeTupleStep R L m weight) := by
  unfold latticeTupleStep
  apply integrable_finsetSum
  intro x _
  apply (integrable_indicator_iff (measurableSet_latticeTupleCell _ _)).mpr
  exact integrableOn_const (latticeTupleCell_ne_top hR _) (by finiteness)

theorem integral_latticeTupleStep_eq {R : ℝ} (hR : 0 < R) (L : ℝ) (m : ℕ)
    (weight : (Fin m → Site) → ℝ) :
    (∫ y, latticeTupleStep R L m weight y) =
      (R⁻¹)^(2*m) * ∑ x : Fin m → latticeBox L, weight (fun i => (x i).val) := by
  unfold latticeTupleStep
  rw [integral_finsetSum]
  · simp_rw [integral_indicator (measurableSet_latticeTupleCell _ _),setIntegral_const,
      measureReal_latticeTupleCell hR,smul_eq_mul,← Finset.mul_sum]
  · intro x _
    apply (integrable_indicator_iff (measurableSet_latticeTupleCell _ _)).mpr
    exact integrableOn_const (latticeTupleCell_ne_top hR _) (by finiteness)

#print axioms latticeTupleStep_eq_floor
#print axioms integral_latticeTupleStep_eq

end KiwiLean.R404.Triangular


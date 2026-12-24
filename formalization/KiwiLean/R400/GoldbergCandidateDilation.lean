import KiwiLean.R400.UpperExtremal
import KiwiLean.R400.GoldbergTraceTenWithStripBounds

/-!
# Exact source dilation for a marked unit-disk Goldberg competitor

The old unit-disk radius is `UpperExtremal.markedRadius`. Expanding
the domain by a positive real R takes the **entire** marked set to
its dilate, with both original analytic multiplicities unchanged.
There is no choice of a minimizing center or minimizing map.
-/
set_option autoImplicit false
set_option Elab.async false

namespace KiwiLean.R400.GoldbergCandidateDilation

open Set Metric UpperExtremal
noncomputable section

/-- The inverse of the source dilation. -/
def shrink (R : ℝ) (z : ℂ) : ℂ := (R : ℂ)⁻¹ * z

/-- Write the original unit-disk function in a disk of radius R. -/
def expand (R : ℝ) (f : ℂ → ℂ) : ℂ → ℂ := f ∘ shrink R

/-- Scaling each marked point gives a genuine embedding, with no collisions. -/
def stretch (R : ℝ) (positive : 0 < R) : ℂ ↪ ℂ :=
  ⟨fun z => (R : ℂ) * z, fun _ _ eq => mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr positive.ne') eq⟩

def expandedMarks (R : ℝ) (positive : 0 < R) (marks : Finset ℂ) : Finset ℂ :=
  marks.map (stretch R positive)

theorem shrink_stretch {R : ℝ} (positive : 0 < R) (z : ℂ) :
    shrink R (stretch R positive z) = z := by
  change (R : ℂ)⁻¹ * ((R : ℂ) * z) = z
  rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr positive.ne'), one_mul]

theorem stretch_shrink {R : ℝ} (positive : 0 < R) (z : ℂ) :
    stretch R positive (shrink R z) = z := by
  change (R : ℂ) * ((R : ℂ)⁻¹ * z) = z
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr positive.ne'), one_mul]

theorem expand_stretch {R : ℝ} (positive : 0 < R) (f : ℂ → ℂ) (z : ℂ) :
    expand R f (stretch R positive z) = f z :=
  congrArg f (shrink_stretch positive z)

theorem norm_stretch {R : ℝ} (positive : 0 < R) (z : ℂ) :
    ‖stretch R positive z‖ = R * ‖z‖ := by
  change ‖(R : ℂ) * z‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg positive.le]

theorem norm_shrink {R : ℝ} (positive : 0 < R) (z : ℂ) :
    ‖shrink R z‖ = ‖z‖ / R := by
  rw [shrink, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg positive.le, div_eq_mul_inv, mul_comm]

theorem shrink_mem_disk_iff {R : ℝ} (positive : 0 < R) (z : ℂ) :
    shrink R z ∈ unitDisk ↔ z ∈ ball (0 : ℂ) R := by
  change ‖shrink R z‖ < 1 ↔ _
  rw [norm_shrink positive, div_lt_iff₀ positive, one_mul, mem_ball, dist_zero_right]

private theorem shrink_analytic (R : ℝ) (z : ℂ) : AnalyticAt ℂ (shrink R) z :=
  analyticAt_const.mul analyticAt_id

private theorem deriv_shrink_ne_zero {R : ℝ} (positive : 0 < R) (z : ℂ) :
    deriv (shrink R) z ≠ 0 := by
  have d : HasDerivAt (shrink R) (R : ℂ)⁻¹ z := by
    unfold shrink
    simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul (R : ℂ)⁻¹
  exact d.deriv.symm ▸ inv_ne_zero (Complex.ofReal_ne_zero.mpr positive.ne')

theorem expand_analytic {R : ℝ} (positive : 0 < R) {f : ℂ → ℂ}
    (analytic : AnalyticOnNhd ℂ f unitDisk) :
    AnalyticOnNhd ℂ (expand R f) (ball (0 : ℂ) R) := by
  intro z hz
  exact (analytic _ ((shrink_mem_disk_iff positive z).mpr hz)).comp (shrink_analytic R z)

theorem expand_exact_marks {R : ℝ} (positive : 0 < R) {f : ℂ → ℂ} {marks : Finset ℂ}
    (exactMarks : ∀ a, a ∈ marks ↔ a ∈ unitDisk ∧ (f a = 0 ∨ f a = 1))
    (z : ℂ) :
    z ∈ expandedMarks R positive marks ↔
      z ∈ ball (0 : ℂ) R ∧ (expand R f z = 0 ∨ expand R f z = 1) := by
  rw [expandedMarks, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have h := (exactMarks a).mp ha
    refine ⟨(shrink_mem_disk_iff positive _).mp ?_, ?_⟩
    · rw [shrink_stretch positive]
      exact h.1
    · rw [expand_stretch positive]
      exact h.2
  · rintro ⟨inside, marked⟩
    refine ⟨shrink R z, (exactMarks _).mpr ⟨(shrink_mem_disk_iff positive z).mpr inside, marked⟩,
      stretch_shrink positive z⟩

/-- The image of the disk's marked points is bounded above by one in modulus,
so each marked modulus is bounded by the existing supremum definition. -/
theorem norm_le_markedRadius {f : ℂ → ℂ} {z : ℂ}
    (inside : z ∈ unitDisk) (marked : f z = 0 ∨ f z = 1) :
    ‖z‖ ≤ markedRadius f := by
  unfold markedRadius
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro _ ⟨x, ⟨hx, _⟩, rfl⟩
    exact hx.le
  · exact ⟨z, ⟨inside, marked⟩, rfl⟩

theorem expanded_marks_unit {R : ℝ} (positive : 0 < R) {f : ℂ → ℂ} {marks : Finset ℂ}
    (exactMarks : ∀ a, a ∈ marks ↔ a ∈ unitDisk ∧ (f a = 0 ∨ f a = 1))
    (small : R * markedRadius f ≤ 1) :
    ∀ z ∈ expandedMarks R positive marks, ‖z‖ ≤ 1 := by
  intro z hz
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨inside, marked⟩ := (exactMarks a).mp ha
  exact (norm_stretch positive a).trans_le
    ((mul_le_mul_of_nonneg_left (norm_le_markedRadius inside marked) positive.le).trans small)

theorem expand_order {R : ℝ} (positive : 0 < R) (f : ℂ → ℂ) (z : ℂ) :
    analyticOrderAt (expand R f) (stretch R positive z) = analyticOrderAt f z := by
  change analyticOrderAt (f ∘ shrink R) (stretch R positive z) = _
  rw [analyticOrderAt_comp_of_deriv_ne_zero (shrink_analytic R _)
    (deriv_shrink_ne_zero positive _), shrink_stretch positive]

theorem expand_zeroMultiplicity {R : ℝ} (positive : 0 < R) (f : ℂ → ℂ) (z : ℂ) :
    goldbergZeroMultiplicity (expand R f) (stretch R positive z) =
      goldbergZeroMultiplicity f z := by
  classical
  simp only [goldbergZeroMultiplicity, expand_stretch positive, analyticOrderNatAt, expand_order positive]

theorem expand_oneMultiplicity {R : ℝ} (positive : 0 < R) (f : ℂ → ℂ) (z : ℂ) :
    goldbergOneMultiplicity (expand R f) (stretch R positive z) =
      goldbergOneMultiplicity f z := by
  classical
  simp only [goldbergOneMultiplicity, expand_stretch positive, analyticOrderNatAt]
  change (if f z = 1 then (analyticOrderAt (expand R (fun u => f u - 1)) (stretch R positive z)).toNat else 0) =
    if f z = 1 then (analyticOrderAt (fun u => f u - 1) z).toNat else 0
  rw [expand_order positive]

theorem expand_zero_total {R : ℝ} (positive : 0 < R) (f : ℂ → ℂ) (marks : Finset ℂ) :
    (∑ z ∈ expandedMarks R positive marks, goldbergZeroMultiplicity (expand R f) z) =
      ∑ z ∈ marks, goldbergZeroMultiplicity f z := by
  rw [expandedMarks, Finset.sum_map]
  exact Finset.sum_congr rfl (fun a _ => expand_zeroMultiplicity positive f a)

theorem expand_one_total {R : ℝ} (positive : 0 < R) (f : ℂ → ℂ) (marks : Finset ℂ) :
    (∑ z ∈ expandedMarks R positive marks, goldbergOneMultiplicity (expand R f) z) =
      ∑ z ∈ marks, goldbergOneMultiplicity f z := by
  rw [expandedMarks, Finset.sum_map]
  exact Finset.sum_congr rfl (fun a _ => expand_oneMultiplicity positive f a)

end
end KiwiLean.R400.GoldbergCandidateDilation

#print axioms KiwiLean.R400.GoldbergCandidateDilation.expand_exact_marks
#print axioms KiwiLean.R400.GoldbergCandidateDilation.expanded_marks_unit
#print axioms KiwiLean.R400.GoldbergCandidateDilation.expand_zero_total
#print axioms KiwiLean.R400.GoldbergCandidateDilation.expand_one_total

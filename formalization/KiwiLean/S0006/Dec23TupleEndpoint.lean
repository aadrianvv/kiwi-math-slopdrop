import KiwiLean.S0006.Dec23TuplePowers
import KiwiLean.S0006.Dec23TupleDensity

/-! Proportional-dimension probability with a completely explicit exponential rate. -/
namespace KiwiLean.S0006.Proportional
open scoped InnerProductSpace ENNReal BigOperators
open MeasureTheory MeasureTheory.Measure Metric Set

/-- A direction with excessive axial projection on the sampled span produces
a witness for the open near-span tuple event. This works even if the sampled
tuple is linearly dependent. -/
theorem nearK_of_axial_violation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (x : Fin k → E) (e z : E) (he : ‖e‖=1) {δ : ℝ} (hδ : 0 < δ)
    (hz : z ∈ Submodule.span ℝ (range x))
    (hbad : (1-δ^2)*‖z‖^2 < (axial e z)^2) : NearK δ e x := by
  have hn : z ≠ 0 := by intro h; simp [h] at hbad
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hn)
  let c := axial e z / ‖z‖^2
  have hnorm : ‖e-c • z‖^2 = 1 - (axial e z)^2/‖z‖^2 := by
    rw [norm_sub_sq_real]
    simp only [norm_smul,Real.norm_eq_abs,he,one_pow,mul_pow,sq_abs,real_inner_smul_right]
    change 1 - 2*(c*axial e z) + c^2*‖z‖^2 = _
    dsimp [c]; field_simp [hp.ne']; ring
  have hquo : 1-δ^2 < (axial e z)^2/‖z‖^2 := (lt_div_iff₀ hp).mpr hbad
  have hdist : ‖e-c • z‖ < δ := (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp (by linarith)
  have hy : c • z ∈ Submodule.span ℝ (range x) := Submodule.smul_mem _ c hz
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  exact ⟨a,by simpa [ha,he] using hdist⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem iid_body_nearEvent_half (J k m : ℕ) {T : Set E} {α : ℝ}
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hm : 0 < m) (hmk : 2*k ≤ m) (hε : α/(m:ℝ) < 1)
    (hJ : Module.finrank ℝ E ≤ J*(Module.finrank ℝ E-k))
    (inner : closedBall (0:E) 1 ⊆ T)
    (outer : T ⊆ closedBall (0:E) (1-α/(m:ℝ))⁻¹) (e : E) (he : ‖e‖=1) :
    Measure.pi (fun _ : Fin k => uniformIn T) (nearEvent k ((1/8:ℝ)^J) e) ≤
      ENNReal.ofReal ((1/2:ℝ)^Module.finrank ℝ E) := by
  have hr : 0 < (1-α/(m:ℝ))⁻¹ := inv_pos.mpr (sub_pos.mpr hε)
  exact (iid_body_nearEvent k hr inner outer (by positivity)
    (pow_le_one₀ (by norm_num : (0:ℝ)≤1/8) (by norm_num)) e he).trans
      (ENNReal.ofReal_le_ofReal (two_pow_tube J k _ hr.le (thin_outer_pow ha ha' hm hmk hε) hJ))

#print axioms nearK_of_axial_violation
#print axioms iid_body_nearEvent_half

end KiwiLean.S0006.Proportional

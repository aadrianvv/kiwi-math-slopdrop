import KiwiLean.R007.RawPacketEnvelope
import KiwiLean.R007.WhiteResidualCap
import KiwiLean.P4a.IsonormalLaw
/-! An actual resampled interval has both exported coordinates bounded by two
with probability at least three quarters, with no constraint on its length
or an independence assumption between the two exports. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
theorem restricted_energy_mono {S T : Set ℝ} (m : MeasurableSet S) (n : MeasurableSet T)
    (h : S ⊆ T) (t : ℝ) :
    ⟪localLoad S m t,localLoad S m t⟫ ≤ ⟪localLoad T n t,localLoad T n t⟫ := by
  rw [restricted_inner,restricted_inner]
  apply setIntegral_mono_set
  · apply Integrable.integrableOn
    apply Integrable.of_integral_ne_zero
    exact (translates_integral t t).trans_ne (by simp [covariance])
  · exact Eventually.of_forall fun x => mul_nonneg (cusp_pos _).le (cusp_pos _).le
  · exact Eventually.of_forall fun _ z => h z

theorem packet_boundary_energy (a b : ℝ) :
    ⟪packetLoad a b a,packetLoad a b a⟫ ≤ 1/2 ∧ ⟪packetLoad a b b,packetLoad a b b⟫ ≤ 1/2 :=
  ⟨(restricted_energy_mono measurableSet_Ioc measurableSet_Ioi (fun _ z => z.1) a).trans_eq (end_energy a),
   (restricted_energy_mono measurableSet_Ioc measurableSet_Iic (fun _ z => z.2) b).trans_eq (past_flux_energy b)⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
include law in
theorem bounded_energy_tail (u : Driving) (hu : ⟪u,u⟫ ≤ 1/2) :
    P.real {w | 2≤|J u w|} ≤ 1/8 := by
  have v := (covariance_self (eval_meas J u).aemeasurable).symm.trans (eval_cov law u u)
  have H := meas_ge_le_variance_div_sq (μ:=P) (Lp.memLp (J u)) (by norm_num : (0:ℝ)<2)
  rw [eval_mean law] at H
  simp only [sub_zero] at H
  have A := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) H
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)),v] at A
  change P.real {w | 2≤|J u w|} ≤ _ at A
  linarith

include law in
theorem packet_replacement_mass (a b : ℝ) :
    3/4 ≤ P.real {w | |J (packetLoad a b a) w|<2 ∧ |J (packetLoad a b b) w|<2} := by
  let L := packetLoad a b a
  let R := packetLoad a b b
  let A := {w | 2≤|J L w|}
  let B := {w | 2≤|J R w|}
  have m (u : Driving) : MeasurableSet {w | 2≤|J u w|} := measurableSet_le measurable_const (continuous_abs.measurable.comp (eval_meas J u))
  have E : {w | |J L w|<2 ∧ |J R w|<2} = (A ∪ B)ᶜ := by
    ext w
    change (|J L w|<2 ∧ |J R w|<2) ↔ ¬(2≤|J L w| ∨ 2≤|J R w|)
    simp only [not_or,not_le]
  change 3/4 ≤ P.real {w | |J L w|<2 ∧ |J R w|<2}
  rw [E,measureReal_compl ((m L).union (m R)),probReal_univ]
  have F := (measureReal_union_le (μ:=P) A B).trans (add_le_add (bounded_energy_tail law L (packet_boundary_energy a b).1)
    (bounded_energy_tail law R (packet_boundary_energy a b).2))
  linarith
#print axioms packet_replacement_mass
end KiwiLean.R007.Gaussian

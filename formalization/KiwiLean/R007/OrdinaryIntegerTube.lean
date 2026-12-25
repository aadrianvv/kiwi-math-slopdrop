import KiwiLean.R007.OrdinaryCompactSoftPrice
import KiwiLean.R007.FiniteReferencePrefactor
import KiwiLean.R007.FiniteMiddleTube

/-! The continuous Gaussian contact bound prices all omitted integer
times at once. Both the wall and the witnesses below are observations
of the original white sheet, without choosing continuous versions in
the final statement. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.P4a
open scoped ENNReal Topology MeasureTheory ProbabilityTheory

def ordinaryIntegerTube {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (T D η E : ℝ) (j : ℕ) : Set Ω :=
  {z | ∃ k : ℕ, log (k:ℝ) ∈ Icc 0 T ∧ j ≤ ⌊endDepth T (log (k:ℝ))⌋₊ ∧
    softProfile T D η (log (k:ℝ)) - E * (exp (-η))^⌊endDepth T (log (k:ℝ))⌋₊ ≤
      J (interior T (log (k:ℝ))) z}

theorem ordinary_integer_tube_meas {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (T D η E : ℝ) (j : ℕ) :
    MeasurableSet (ordinaryIntegerTube J T D η E j) := by
  simp only [ordinaryIntegerTube,ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases time : log (k:ℝ) ∈ Icc 0 T
  · by_cases deep : j ≤ ⌊endDepth T (log (k:ℝ))⌋₊
    · simp only [time,deep,true_and]
      exact measurableSet_le measurable_const (eval_meas J _)
    · simp [deep]
  · simp [time]

theorem ordinary_integer_tube_price {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T D η E : ℝ} {j : ℕ},
      1 ≤ T → 0 ≤ D → 0 < η → 0 < E → E * (exp (-η))^j ≤ 1/2 →
      (P.restrict (ordinarySoftWall J T D η)).real (ordinaryIntegerTube J T D η E j) ≤
        (C * E * (exp (-η))^j / (1 - exp (-η))) * softMass P J T D η := by
  obtain ⟨C,c0,S⟩ := finite_middle_tube law
  obtain ⟨_,_,U,_,_,meas,cont,rep,_⟩ := finite_reference_continuous_prefactor law
  refine ⟨C,c0,?_⟩
  intro T D η E j time dp hp ep small
  have t0 := zero_le_one.trans time
  let A := ordinarySoftWall J T D η
  let b := softProfile T D η
  let A' := {z | ∀ t ∈ Icc 0 T, U T t z ≤ b t}
  have wall : A =ᵐ[P] A' := by
    filter_upwards [ae_all_iff.mpr (fun q => rep T _ (grid_mem t0 q))] with z eq
    apply propext
    have H := grid_test t0 ((cont T z).sub (soft_profile_cont T D η))
    simpa only [A,A',b,ordinarySoftWall,Set.mem_ofPred_eq,eq,Pi.sub_apply,sub_nonpos] using H
  have H := S time (exp_pos _) (exp_lt_one_iff.mpr (neg_lt_zero.mpr hp)) ep small
    (U T) b (meas T) (cont T) (rep T) (soft_profile_cont T D η) (fun _ _ => mul_nonneg dp (exp_pos _).le)
  dsimp only at H
  rw [← measureReal_congr wall] at H
  rw [measureReal_restrict_apply (ordinary_integer_tube_meas J T D η E j)]
  apply le_trans _ H
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  have read : ∀ᵐ z ∂P, ∀ k : ℕ, log (k:ℝ) ∈ Icc 0 T →
      J (interior T (log (k:ℝ))) z = U T (log (k:ℝ)) z :=
    ae_all_iff.mpr (fun _ => ae_all_iff.mpr (fun ht => rep T _ ht))
  filter_upwards [wall,read] with z wz rz
  rintro ⟨⟨k,tk,deep,tube⟩,az⟩
  rw [rz k tk] at tube
  exact ⟨wz ▸ az,_,tk,deep,tube⟩

#print axioms ordinary_integer_tube_price
end KiwiLean.R007.Gaussian

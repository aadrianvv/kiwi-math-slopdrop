import KiwiLean.R007.OrdinaryEntranceMinimum

/-! Lift the one-letter strip estimate to the actual retained experiment.
Both the reference measure and the uniform horizon may vary. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem entrance_uniform_law {m j : ℕ} (big : (2^j)^2 ≤ m) :
    MeasurePreserving (fun u b => u (entranceIndex big b)) (permanentUniforms m)
      (entranceUniforms j) := by
  let ν := fun _ : PacketIndex m => (volume : Measure unitInterval).prod (volume : Measure unitInterval)
  let X := fun (i : PacketIndex m) (x : PacketIndex m → unitInterval × unitInterval) => x i
  have I : iIndepFun X (Measure.pi ν) :=
    iIndepFun_pi (μ:=ν) (X:=fun _ y => y) (fun _ => measurable_id.aemeasurable)
  have H : HasLaw (fun u b => u (entranceIndex big b)) (entranceUniforms j) (permanentUniforms m) :=
    (I.precomp (g:=entranceIndex big) (entranceIndex big).injective).hasLaw_pi
      (fun i => (measurePreserving_eval ν (entranceIndex big i)).hasLaw)
  exact H.measurePreserving (Measurable.of_eval (fun i => measurable_pi_apply (entranceIndex big i)))

theorem entrance_data_measurable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {m j : ℕ} (big : (2^j)^2 ≤ m) :
    Measurable (entranceData J big) := by
  have E : Measurable (sheetRead J (entranceLoad j)) :=
    Measurable.of_eval (fun i => eval_meas J _)
  exact ((E.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
    (E.comp (measurable_snd.comp measurable_fst))).prodMk
      ((entrance_uniform_law big).measurable.comp measurable_snd)

theorem entrance_min_price {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P)
    (A : Set Ω) {m j K : ℕ} (big : (2^(j+1))^2 ≤ m) (kp : 0 < K) {δ : ℝ} (dp : 0 ≤ δ) :
    let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms m)
    Q.real {z | |entranceMin (j+1) kp (entranceData J big z)| ≤ δ} ≤ (2*δ) * P.real A := by
  intro Q
  let Y := ((P.restrict A).prod P).prod P
  let B := {z | |entranceMin (j+1) kp (entranceData J big z)| ≤ δ}
  have mb : MeasurableSet B := measurableSet_le
    (continuous_abs.measurable.comp ((entrance_min_measurable _ kp).comp
      (entrance_data_measurable J big))) measurable_const
  have H : Q B ≤ ENNReal.ofReal (2*δ) * P A := by
    change Y.prod (permanentUniforms m) B ≤ _
    rw [Measure.prod_apply mb]
    apply (lintegral_mono (g:=fun _ => ENNReal.ofReal (2*δ)) ?_).trans_eq
    · rw [lintegral_const]
      unfold Y
      rw [← Set.univ_prod_univ,Measure.prod_prod,← Set.univ_prod_univ,Measure.prod_prod]
      simp only [Measure.restrict_apply_univ,measure_univ,mul_one]
    intro x
    let y : EntranceSheets (j+1) := (sheetRead J (entranceLoad _) x.1.1,sheetRead J (entranceLoad _) x.2)
    let D := {u | |entranceMin (j+1) kp (y,u)| ≤ δ}
    have md : MeasurableSet D := measurableSet_le (continuous_abs.measurable.comp
      ((entrance_min_measurable _ kp).comp measurable_prodMk_left)) measurable_const
    exact ((entrance_uniform_law big).measure_preimage md.nullMeasurableSet).trans_le
      (entrance_min_uniform_strip kp y dp)
  have F := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P A)) H
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at F
  exact F

#print axioms entrance_uniform_law
#print axioms entrance_min_price
end KiwiLean.R007.BlockApprox

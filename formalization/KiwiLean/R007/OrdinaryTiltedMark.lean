import KiwiLean.R007.OrdinaryTiltedTransfer
import KiwiLean.R007.OrdinarySumExport

/-! Translate the reserve readout jointly at all mesh points. Both
the slope and the terminal lower bound are now fixed Borel offsets. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox
open scoped ENNReal Topology

def tiltedExitMark {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (a θ r d : ℝ) (p R : ℕ) (L : ℝ) :
    Set (Ω × (Fin (p+1) → ℝ)) :=
  {z | ∀ i, 0 ≤ -(z.2 i + J (ordinaryExitProbe true a θ p R L i) z.1 + exitOffset a θ r d i)}

theorem tilted_exit_mark_meas {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (a θ r d : ℝ) (p R : ℕ) (L : ℝ) :
    MeasurableSet (tiltedExitMark J a θ r d p R L) := by
  simp only [tiltedExitMark,ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const
    ((((measurable_pi_apply i).comp measurable_snd).add
      ((eval_meas J _).comp measurable_fst)).add_const _).neg

theorem tilted_cap_identity {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (μ : Measure Ω) [IsFiniteMeasure μ] {m j K : ℕ} (big : (2^j)^2 ≤ m)
    (kp : 0 < K) (a θ r d : ℝ) (p R : ℕ) (L : ℝ) :
    let T := log ((m : ℝ)+1)
    let Q := (((μ.prod P).prod P).prod (permanentUniforms m))
    let v := ordinaryExitProbe false a θ p R L
    let B := ordinaryRightMark j (tiltedExitMark J a θ r d p R L)
    Q.real ((entranceData J big ⁻¹' ordinaryEntranceMark j kp) ∩
        {z | 0 ≤ tiltedMinimum J a θ r d p R m z.1.1}) =
      ((ordinaryCapLaw P j).prod μ).real
        (ordinaryCapEvent J L T v (ordinaryLeftMark J j kp) B) := by
  intro T Q v B
  let V := Fin (p+1) → ℝ
  let g := observedExitProbe J true a θ p R L T
  let g₀ := fun z i => J (ordinaryExitProbe true a θ p R L i) z
  let h := observedExitProbe J false a θ p R L T
  have gh : Measurable h := Measurable.of_eval fun _ => eval_meas J _
  have gL : MeasurePreserving g P (P.map g₀) :=
    ⟨Measurable.of_eval (fun _ => eval_meas J _),
      (translated_raw_law law (ordinaryExitProbe true a θ p R L) (T-L)).map_eq⟩
  have gL₀ : MeasurePreserving g₀ P (P.map g₀) := ⟨Measurable.of_eval (fun _ => eval_meas J _),rfl⟩
  let Y := ((Ω × V) × Ω) × (PacketIndex m → unitInterval × unitInterval)
  let E := {z : Y | ordinaryEntranceInput J big ((z.1.1.1,z.1.2),z.2) ∈ ordinaryEntranceMark j kp ∧
    ∀ i, 0 ≤ -(h z.1.1.1 i + z.1.1.2 i + exitOffset a θ r d i)}
  have me : MeasurableSet E := by
    refine MeasurableSet.inter ((ordinary_entrance_mark_meas j kp).preimage
      ((ordinary_entrance_input_meas J big).comp (show Measurable
        (fun z : Y => ((z.1.1.1,z.1.2),z.2)) by dsimp only [Y]; fun_prop))) ?_
    change MeasurableSet {z : Y | ∀ i, 0 ≤ -(h z.1.1.1 i + z.1.1.2 i + exitOffset a θ r d i)}
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    have d1 : Measurable (fun z : Y => h z.1.1.1) :=
      gh.comp (by dsimp only [Y]; fun_prop)
    have d2 : Measurable (fun z : Y => z.1.1.2) := by dsimp only [Y]; fun_prop
    exact measurableSet_le measurable_const
      ((((measurable_pi_apply i).comp d1).add ((measurable_pi_apply i).comp d2)).add_const _).neg
  have left := (((MeasurePreserving.id μ).prod gL).prod (MeasurePreserving.id P)).prod
    (MeasurePreserving.id (permanentUniforms m))
  have right := (((MeasurePreserving.id μ).prod gL₀).prod (MeasurePreserving.id P)).prod
    (MeasurePreserving.id (permanentUniforms m))
  have eq : (entranceData J big ⁻¹' ordinaryEntranceMark j kp) ∩
      {z | 0 ≤ tiltedMinimum J a θ r d p R m z.1.1} =
      Prod.map (Prod.map (Prod.map id g) id) id ⁻¹' E := by
    ext z
    apply and_congr_right
    intro _
    simp only [tiltedMinimum,exitGridMinimum,Finset.le_inf'_iff,Finset.mem_univ,true_implies,
      mem_ofPred_eq,shiftedExitPairRead,shiftedExitRead,h,g,observedExitProbe,
      ordinary_exit_probe_translation,Prod.map,id_eq,T]
    rfl
  rw [eq,left.measureReal_preimage me.nullMeasurableSet,
    ← right.measureReal_preimage me.nullMeasurableSet]
  exact ordinary_joint_cap_law J μ big kp v (tilted_exit_mark_meas J a θ r d p R L) (T-L)

#print axioms tilted_cap_identity
end KiwiLean.R007.Gaussian

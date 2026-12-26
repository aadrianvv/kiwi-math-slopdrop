import KiwiLean.R007.OrdinaryIntegerExitApproximation

/-! A single measurable right mark, including the independent reserve,
for any sufficiently long observation cap. Translate the main sheet
pathwise. Stationarity is used only for the independent reserve, with
its entire finite stencil observed jointly. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox
open scoped ENNReal Topology

def ordinaryExitProbe (r : Bool) (a θ : ℝ) (p R : ℕ) (L : ℝ) (i : Fin (p+1)) : Driving :=
  exitLimitLoad r L (exp (-(R : ℝ))) θ (ordinaryExitPoint a i)

theorem ordinary_exit_probe_supported (r : Bool) (a θ : ℝ) (p R : ℕ)
    {L : ℝ} (width : (R : ℝ) ≤ L) (i : Fin (p+1)) :
    sheetSupported (Ioc 0 L) (ordinaryExitProbe r a θ p R L i) :=
  exitLimit_supported _ (exp_le_exp.mpr (neg_le_neg width)) _ _

theorem ordinary_exit_probe_translation (r : Bool) (a θ : ℝ) (p R : ℕ)
    (L T : ℝ) (i : Fin (p+1)) :
    whiteShift (T-L) (ordinaryExitProbe r a θ p R L i) =
      whiteShift (T-R) (ordinaryExitProbe r a θ p R R i) := by
  simp only [ordinaryExitProbe,exitLimitLoad,white_shift_composition,sub_add_cancel]

def ordinaryExitMark {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (a θ : ℝ) (p R : ℕ) (L : ℝ) :
    Set (Ω × (Fin (p+1) → ℝ)) :=
  {z | ∀ i, 0 ≤ -(z.2 i + J (ordinaryExitProbe true a θ p R L i) z.1)}

theorem ordinary_exit_mark_meas {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (a θ : ℝ) (p R : ℕ) (L : ℝ) :
    MeasurableSet (ordinaryExitMark J a θ p R L) := by
  simp only [ordinaryExitMark,ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const
    (((measurable_pi_apply i).comp measurable_snd).add ((eval_meas J _).comp measurable_fst)).neg

def observedExitProbe {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (r : Bool) (a θ : ℝ) (p R : ℕ)
    (L T : ℝ) (z : Ω) (i : Fin (p+1)) : ℝ :=
  J (whiteShift (T-L) (ordinaryExitProbe r a θ p R L i)) z

theorem observed_exit_minimum_iff {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (a θ : ℝ) (p R m : ℕ) (L : ℝ) (z : Ω × Ω) :
    let T := log ((m : ℝ)+1)
    0 ≤ shiftedExitMinimum J a θ p R m z ↔
      ∀ i, 0 ≤ -(observedExitProbe J false a θ p R L T z.1 i +
        observedExitProbe J true a θ p R L T z.2 i) := by
  intro T
  simp only [shiftedExitMinimum,exitGridMinimum,Finset.le_inf'_iff,Finset.mem_univ,true_implies,
    shiftedExitPairRead,shiftedExitRead,observedExitProbe,ordinary_exit_probe_translation]
  rfl

theorem fixed_exit_mark_identity {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    (a θ : ℝ) (p R m : ℕ) (L : ℝ)
    {B : Set ((Ω × Ω) × X)} (mb : MeasurableSet B) :
    let T := log ((m : ℝ)+1)
    let Q := ((μ.prod P).prod P).prod ν
    let entrance := {z : ((Ω × Ω) × Ω) × X | ((z.1.1.1,z.1.2),z.2) ∈ B}
    Q.real (entrance ∩ {z | 0 ≤ shiftedExitMinimum J a θ p R m z.1.1}) =
      Q.real (entrance ∩ {z | (z.1.1.2,observedExitProbe J false a θ p R L T z.1.1.1)
        ∈ ordinaryExitMark J a θ p R L}) := by
  intro T Q entrance
  let V := Fin (p+1) → ℝ
  let g := observedExitProbe J true a θ p R L T
  let g₀ := fun z i => J (ordinaryExitProbe true a θ p R L i) z
  let d := observedExitProbe J false a θ p R L T
  have gd : Measurable d := Measurable.of_eval fun _ => eval_meas J _
  have gL : MeasurePreserving g P (P.map g₀) :=
    ⟨Measurable.of_eval (fun _ => eval_meas J _),
      (translated_raw_law law (ordinaryExitProbe true a θ p R L) (T-L)).map_eq⟩
  have gL₀ : MeasurePreserving g₀ P (P.map g₀) := ⟨Measurable.of_eval (fun _ => eval_meas J _),rfl⟩
  let Y := ((Ω × V) × Ω) × X
  let E := {z : Y | ((z.1.1.1,z.1.2),z.2) ∈ B ∧ ∀ i, 0 ≤ -(d z.1.1.1 i + z.1.1.2 i)}
  have me : MeasurableSet E := by
    refine MeasurableSet.inter (mb.preimage (show Measurable (fun z : Y => ((z.1.1.1,z.1.2),z.2))
      by dsimp only [Y]; fun_prop)) ?_
    change MeasurableSet {z : Y | ∀ i, 0 ≤ -(d z.1.1.1 i + z.1.1.2 i)}
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    have d1 : Measurable (fun z : Y => d z.1.1.1) :=
      gd.comp (by dsimp only [Y]; fun_prop)
    have d2 : Measurable (fun z : Y => z.1.1.2) := by dsimp only [Y]; fun_prop
    exact measurableSet_le measurable_const
      (((measurable_pi_apply i).comp d1).add ((measurable_pi_apply i).comp d2)).neg
  have left := (((MeasurePreserving.id μ).prod gL).prod (MeasurePreserving.id P)).prod
    (MeasurePreserving.id ν)
  have right := (((MeasurePreserving.id μ).prod gL₀).prod (MeasurePreserving.id P)).prod
    (MeasurePreserving.id ν)
  have eq : entrance ∩ {z | 0 ≤ shiftedExitMinimum J a θ p R m z.1.1} =
      Prod.map (Prod.map (Prod.map id g) id) id ⁻¹' E := by
    ext z
    exact and_congr_right (fun _ => observed_exit_minimum_iff J a θ p R m L z.1.1)
  rw [eq,left.measureReal_preimage me.nullMeasurableSet]
  exact (right.measureReal_preimage me.nullMeasurableSet).symm

#print axioms ordinary_exit_probe_supported
#print axioms fixed_exit_mark_identity
end KiwiLean.R007.Gaussian

import KiwiLean.R007.OrdinaryIntegerEntranceCap
import KiwiLean.R007.OrdinaryIntegerExitCap

/-! Put both fixed caps on the same horizon-independent auxiliary
probability space. The only remaining moving white readout is the
translation of the right cap of the retained sheet. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox
open scoped ENNReal Topology MeasureTheory ProbabilityTheory

abbrev OrdinaryCapAux (Ω : Type) (j : ℕ) := (Ω × Ω) × EntranceUniform j

def ordinaryCapLaw {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (j : ℕ) :
    Measure (OrdinaryCapAux Ω j) := (P.prod P).prod (entranceUniforms j)

instance ordinary_cap_probability {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (j : ℕ) : IsProbabilityMeasure (ordinaryCapLaw P j) := by
  unfold ordinaryCapLaw
  infer_instance

def ordinaryCapSample {Ω : Type} {m j : ℕ} (big : (2^j)^2 ≤ m)
    (z : PermanentSample Ω m) : OrdinaryCapAux Ω j × Ω :=
  (((z.1.1.2,z.1.2),fun i => z.2 (entranceIndex big i)),z.1.1.1)

theorem ordinary_cap_sample_law {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure Ω) [IsFiniteMeasure μ]
    {m j : ℕ} (big : (2^j)^2 ≤ m) :
    MeasurePreserving (ordinaryCapSample big)
      (((μ.prod P).prod P).prod (permanentUniforms m)) ((ordinaryCapLaw P j).prod μ) := by
  have E := (measurePreserving_prodAssoc μ P P).prod (entrance_uniform_law big)
  have H := (measurePreserving_prodAssoc μ (P.prod P) (entranceUniforms j)).comp E
  exact Measure.measurePreserving_swap.comp H

def ordinaryLeftMark {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (j : ℕ) {K : ℕ} (kp : 0 < K) :
    Set (OrdinaryCapAux Ω j × (EntranceCellIndex j → ℝ)) :=
  {z | ((z.2,sheetRead J (entranceLoad j) z.1.1.2),z.1.2) ∈ ordinaryEntranceMark j kp}

theorem ordinary_left_mark_meas {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (j : ℕ) {K : ℕ} (kp : 0 < K) :
    MeasurableSet (ordinaryLeftMark J j kp) := by
  have m : Measurable (sheetRead J (entranceLoad j)) :=
    Measurable.of_eval (fun _ => eval_meas J _)
  exact (ordinary_entrance_mark_meas j kp).preimage
    ((measurable_snd.prodMk (m.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))).prodMk
      (measurable_snd.comp measurable_fst))

def ordinaryRightMark {Ω : Type} (j : ℕ) {p : ℕ} (D : Set (Ω × (Fin (p+1) → ℝ))) :
    Set (OrdinaryCapAux Ω j × (Fin (p+1) → ℝ)) :=
  {z | (z.1.1.1,z.2) ∈ D}

theorem ordinary_right_mark_meas {Ω : Type} [MeasurableSpace Ω] (j : ℕ) {p : ℕ}
    {D : Set (Ω × (Fin (p+1) → ℝ))} (md : MeasurableSet D) :
    MeasurableSet (ordinaryRightMark j D) :=
  md.preimage ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)

theorem white_shift_origin (u : Driving) : whiteShift 0 u = u := by
  apply (whiteShift 0).injective
  rw [white_shift_composition,zero_add]

theorem ordinary_joint_cap_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P)
    (μ : Measure Ω) [IsFiniteMeasure μ] {m j K p : ℕ} (big : (2^j)^2 ≤ m)
    (kp : 0 < K) (v : Fin (p+1) → Driving) {D : Set (Ω × (Fin (p+1) → ℝ))}
    (md : MeasurableSet D) (c : ℝ) :
    let Q := (((μ.prod P).prod P).prod (permanentUniforms m))
    Q.real ((entranceData J big ⁻¹' ordinaryEntranceMark j kp) ∩
      {z | (z.1.1.2,fun i => J (whiteShift c (v i)) z.1.1.1) ∈ D}) =
    ((ordinaryCapLaw P j).prod μ).real {z |
      (z.1,rawCapRead J 0 (entranceLoad j) z.2) ∈ ordinaryLeftMark J j kp ∧
      (z.1,rawCapRead J c v z.2) ∈ ordinaryRightMark j D} := by
  intro Q
  let E := {z : OrdinaryCapAux Ω j × Ω |
    (z.1,rawCapRead J 0 (entranceLoad j) z.2) ∈ ordinaryLeftMark J j kp ∧
    (z.1,rawCapRead J c v z.2) ∈ ordinaryRightMark j D}
  have L : Measurable (rawCapRead J 0 (entranceLoad j)) := Measurable.of_eval (fun _ => eval_meas J _)
  have R : Measurable (rawCapRead J c v) := Measurable.of_eval (fun _ => eval_meas J _)
  have me : MeasurableSet E :=
    ((ordinary_left_mark_meas J j kp).preimage (measurable_fst.prodMk (L.comp measurable_snd))).inter
      ((ordinary_right_mark_meas j md).preimage (measurable_fst.prodMk (R.comp measurable_snd)))
  refine Eq.trans ?_ ((ordinary_cap_sample_law P μ big).measureReal_preimage me.nullMeasurableSet)
  have eq : rawCapRead J 0 (entranceLoad j) = sheetRead J (entranceLoad j) := by
    funext w i
    rw [rawCapRead,white_shift_origin]
    rfl
  rw [eq]
  rfl

#print axioms ordinary_cap_sample_law
#print axioms ordinary_joint_cap_law
end KiwiLean.R007.Gaussian

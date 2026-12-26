import KiwiLean.R033.WindowTiltRestrict

/-! Doubling the weight of an event avoids any division by its
probability. This also covers arbitrary sequences of rare events. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal MeasureTheory Topology

variable {X : Type} [MeasurableSpace X]

def twiceEvent (P : ProbabilityMeasure X) (A : Set X) : ProbabilityMeasure X :=
  let μ : Measure X := P
  ⟨(1 + μ A)⁻¹ • (μ + μ.restrict A),⟨by
    simp only [Measure.smul_apply,smul_eq_mul,Measure.add_apply,Measure.restrict_apply_univ,
      measure_univ]
    exact ENNReal.inv_mul_cancel (by simp) (by finiteness)⟩⟩

theorem twiceEvent_real (P : ProbabilityMeasure X) (A : Set X)
    {B : Set X} (mb : MeasurableSet B) :
    let μ : Measure X := P
    (twiceEvent P A : Measure X).real B = (μ.real B + μ.real (B ∩ A)) / (1 + μ.real A) := by
  intro μ
  change (((1 + μ A)⁻¹ • (μ + μ.restrict A) : Measure X) B).toReal = _
  rw [Measure.smul_apply,smul_eq_mul,Measure.add_apply,Measure.restrict_apply mb,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_add (by finiteness) (measure_ne_top μ A),
    ENNReal.toReal_one,ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),div_eq_mul_inv]
  exact mul_comm ..

def RemoteEvents (A : ℕ → Set ReverseHistory) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ᶠ n in atTop,
    ∃ B : Set ReverseHistory, MeasurableSet B ∧ A n = suffixAt m ⁻¹' B

theorem WindowHistories.twice {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory} {s : ℝ} {l : ℕ → ℝ}
    {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ} (p : WindowHistories F P s l K g)
    {A : ℕ → Set ReverseHistory} (remote : RemoteEvents A) :
    WindowTilt F (fun n => twiceEvent (P n) (A n)) s l K g 2 := by
  refine ⟨by norm_num,p.grow,⟨P,p,?_⟩,?_⟩
  · intro i m B mb
    have ms := (reverseAt_continuous m).measurable
    simp only [measureReal_def,ProbabilityMeasure.map_apply' _ ms.aemeasurable mb]
    change (twiceEvent (P i) (A i) : Measure ReverseHistory).real (reverseAt m ⁻¹' B) ≤ _
    rw [twiceEvent_real _ _ (ms mb)]
    let μ : Measure ReverseHistory := P i
    let T := reverseAt m ⁻¹' B
    change (μ.real T + μ.real (T ∩ A i)) / (1 + μ.real (A i)) ≤ 2 * μ.real T
    have h := measureReal_mono (μ:=μ) (inter_subset_left (s:=T) (t:=A i))
    have z := mul_nonneg (measureReal_nonneg (μ:=μ) (s:=T)) (measureReal_nonneg (μ:=μ) (s:=A i))
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  · intro m hm
    filter_upwards [p.grow.eventually_le_atBot (reverseClock s m),remote m hm]
      with n cut h
    obtain ⟨B,mb,eq⟩ := h
    have ms := (reverseSplit_continuous m).measurable
    rw [eq]
    let μ : Measure ReverseHistory := P n
    let T := suffixAt m ⁻¹' B
    let R : Measure ReverseHistory := (1 + μ T)⁻¹ • (μ + μ.restrict T)
    change _ ∘ₘ R.map (reverseSplit m) = R.map (reverseSplit m)
    unfold R
    rw [Measure.map_smul _ ms.aemeasurable,Measure.map_add _ _ ms,
      Measure.comp_smul,Measure.comp_add]
    rw [show μ = (P n : Measure ReverseHistory) from rfl, p.stationary n cut]
    rw [show T = suffixAt m ⁻¹' B from rfl, p.restrict_stationary n cut mb]

#print axioms WindowHistories.twice
end KiwiLean.R033

import KiwiLean.P5d.RestartLower
import KiwiLean.P5d.WordScore

/-! A weak condition on the statistic: the optimum on a consecutive
subword never exceeds the full optimum. It turns the one-block success
probability into an exponentially small failure bound. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory
noncomputable section

variable {E Ω : Type} [MeasurableSpace E] [Zero E] [MeasurableSpace Ω]
    {F : ℕ → (ℕ → E) → ℕ} {X : Ω → ℕ → E} {μ : Measure Ω}
    {k m : ℕ}

theorem WordScore.failure_independent (h : WordScore F) (hx : WordIID X μ (k+m)) (u : ℕ) :
    IndepSet {ω | F k (X ω) < u} {ω | F m (shiftWord k (X ω)) < u} μ := by
  let M (i : Fin (k+m)) := MeasurableSpace.comap (fun ω ↦ X ω i.val) inferInstance
  have hm (i : Fin (k+m)) : M i ≤ ‹MeasurableSpace Ω› :=
    ((measurable_pi_apply i.val).comp hx.measurable).comap_le
  have hd : Disjoint {i : Fin (k+m) | i.val < k} {i : Fin (k+m) | k ≤ i.val} :=
    Set.disjoint_left.mpr (fun i hi hj ↦ not_lt_of_ge (show k ≤ i.val from hj) hi)
  have he : {ω | F k (X ω) < u} = {ω | u ≤ F k (X ω)}ᶜ := by ext; simp
  have he' : {ω | F m (shiftWord k (X ω)) < u} = {ω | u ≤ F m (shiftWord k (X ω))}ᶜ :=
    by ext; simp
  rw [he,he']
  apply (indep_iSup_of_disjoint hm hx.independent.iIndep hd).indepSet_of_measurableSet
  · let _ : MeasurableSpace Ω := ⨆ i ∈ {r : Fin (k+m) | r.val < k}, M i
    apply MeasurableSet.compl
    apply h.prefix_measurable (X := X) (m := k)
    intro l hl
    let i : Fin (k+m) := ⟨l,by omega⟩
    exact Measurable.of_comap_le
      (le_iSup₂_of_le i (show i ∈ {r : Fin (k+m) | r.val < k} from hl) le_rfl)
  · let _ : MeasurableSpace Ω := ⨆ i ∈ {r : Fin (k+m) | k ≤ r.val}, M i
    apply MeasurableSet.compl
    apply h.prefix_measurable (X := fun ω ↦ shiftWord k (X ω)) (m := m)
    intro l hl
    let i : Fin (k+m) := ⟨k+l,by omega⟩
    exact Measurable.of_comap_le
      (le_iSup₂_of_le i (show i ∈ {r : Fin (k+m) | k ≤ r.val} from Nat.le_add_right k l) le_rfl)

variable [IsProbabilityMeasure μ]

theorem WordScore.lower_power (h : WordScore F) (hx : ∀ n, WordIID X μ n)
    (hf : ∀ i j x, F j (shiftWord i x) ≤ F (i+j) x) (m u j : ℕ) :
    μ.real {ω | F (j*m) (X ω) < u} ≤ (μ.real {ω | F m (X ω) < u})^j := by
  induction j with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ j ih =>
    rw [Nat.succ_mul,pow_succ]
    let k := j*m
    let A := {ω | F k (X ω) < u}
    let D := {ω | F m (shiftWord k (X ω)) < u}
    have hs : {ω | F (k+m) (X ω) < u} ⊆ A ∩ D :=
      fun ω hw ↦ ⟨(h.mono (Nat.le_add_right k m) _).trans_lt hw,(hf k m _).trans_lt hw⟩
    have hi : μ.real (A ∩ D) = μ.real A * μ.real D :=
      (congrArg ENNReal.toReal (h.failure_independent (hx (k+m)) u).measure_inter_eq_mul).trans
        ENNReal.toReal_mul
    have hd : μ.real D = μ.real {ω | F m (X ω) < u} := by
      have he : D = {ω | u ≤ F m (shiftWord k (X ω))}ᶜ := by ext; simp [D]
      have he' : {ω | F m (X ω) < u} = {ω | u ≤ F m (X ω)}ᶜ := by ext; simp
      have hm : Measurable (fun ω ↦ shiftWord k (X ω)) :=
        measurable_pi_iff.mpr (fun i ↦ (measurable_pi_apply (k+i)).comp (hx 0).measurable)
      have ha : MeasurableSet {ω | u ≤ F m (shiftWord k (X ω))} :=
        (h.measurable m u).preimage hm
      have hb : MeasurableSet {ω | u ≤ F m (X ω)} :=
        (h.measurable m u).preimage (hx 0).measurable
      rw [he,he',probReal_compl_eq_one_sub ha,probReal_compl_eq_one_sub hb,
        h.window_law (hx (k+m)) (le_refl (k+m))]
    rw [hd] at hi
    exact (measureReal_mono hs (measure_ne_top μ _)).trans
      (hi.le.trans (mul_le_mul_of_nonneg_right ih measureReal_nonneg))

theorem WordScore.lower_blocks (h : WordScore F) (hx : ∀ n, WordIID X μ n)
    (hf : ∀ i j x, F j (shiftWord i x) ≤ F (i+j) x)
    (hm : 1 ≤ countMean μ (wordPrefix F X m)) (j : ℕ) :
    μ.real {ω | (F (j*m) (X ω):ℝ) < countMean μ (wordPrefix F X m)/2} ≤ (3/4:ℝ)^j := by
  let t := countMean μ (wordPrefix F X m)/2
  have he (n : ℕ) : {ω | (F n (X ω):ℝ) < t} = {ω | F n (X ω) < ⌈t⌉₊} := by
    ext ω
    change ((F n (X ω):ℝ) < t) ↔ F n (X ω) < ⌈t⌉₊
    exact Nat.lt_ceil.symm
  rw [he (j*m)]
  apply (h.lower_power hx hf m _ j).trans
  apply pow_le_pow_left₀ measureReal_nonneg _ j
  have hm' : MeasurableSet {ω | t ≤ (F m (X ω):ℝ)} := by
    have hh : {ω | t ≤ (F m (X ω):ℝ)} = {ω | ⌈t⌉₊ ≤ F m (X ω)} :=
      by
        ext ω
        change t ≤ (F m (X ω):ℝ) ↔ ⌈t⌉₊ ≤ F m (X ω)
        exact Nat.ceil_le.symm
    rw [hh]
    exact (h.measurable m _).preimage (hx m).measurable
  have hh : 1/4 ≤ μ.real {ω | t ≤ (F m (X ω):ℝ)} :=
    (h.restart (hx m)).half_mean hm
  rw [← he m,show {ω | (F m (X ω):ℝ) < t} = {ω | t ≤ (F m (X ω):ℝ)}ᶜ by ext; simp,
    probReal_compl_eq_one_sub hm']
  linarith only [hh]

#print axioms WordScore.lower_blocks
end
end KiwiLean.P5d

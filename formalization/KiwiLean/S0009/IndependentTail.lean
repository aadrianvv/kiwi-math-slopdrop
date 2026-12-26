import Mathlib.Probability.Independence.Basic

/-! A zero-one lemma which only needs equality of an event after each
finite prefix is erased. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology
open MeasurableSpace
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

abbrev observed (X : ℕ → Ω → ℤ) (s : Set ℕ) :=
  ⨆ i ∈ s, MeasurableSpace.comap (X i) inferInstance

variable {X : ℕ → Ω → ℤ}

lemma observed_le (h : ∀ i, Measurable (X i)) (s : Set ℕ) :
    observed X s ≤ mΩ := iSup₂_le (fun i _ => (h i).comap_le)

omit mΩ in
lemma observed_mono {s t : Set ℕ} (st : s ⊆ t) : observed X s ≤ observed X t :=
  iSup₂_le (fun i hi => le_iSup₂_of_le i (st hi) le_rfl)

omit [IsProbabilityMeasure μ] in
lemma observed_indep (h : ∀ i, Measurable (X i)) (ind : iIndepFun X μ)
    {s t : Set ℕ} (st : Disjoint s t) : Indep (observed X s) (observed X t) μ :=
  indep_iSup_of_disjoint (fun i => (h i).comap_le) ind st

omit mΩ in
lemma observed_meas {s : Set ℕ} {i : ℕ} (hi : i ∈ s) :
    Measurable[observed X s] (X i) :=
  Measurable.of_comap_le (le_iSup₂_of_le i hi le_rfl)

lemma tail_indep (h : ∀ i, Measurable (X i)) (ind : iIndepFun X μ) :
    Indep (⨆ i, observed X (Iio i)) (⨅ i, observed X (Ici i)) μ := by
  apply indep_iSup_of_directed_le
  · intro i
    exact indep_of_indep_of_le_right (observed_indep h ind (show Disjoint (Iio i) (Ici i) from Set.disjoint_left.mpr fun _ l r => (show _ < i from l).not_ge r))
      (iInf_le _ i)
  · exact fun _ => observed_le h _
  · exact (iInf_le _ 0).trans (observed_le h _)
  · intro i j
    refine ⟨max i j,observed_mono (Iio_subset_Iio (le_max_left _ _)),
      observed_mono (Iio_subset_Iio (le_max_right _ _))⟩

theorem finite_change_one (h : ∀ i, Measurable (X i)) (ind : iIndepFun X μ)
    {E : Set (ℕ → ℤ)} (me : MeasurableSet E)
    (same : ∀ m : ℕ, ∀ w v : ℕ → ℤ, (∀ i, m ≤ i → w i = v i) → (w ∈ E ↔ v ∈ E))
    (p : 0 < μ {ω | (fun i => X i ω) ∈ E}) : ∀ᵐ ω ∂μ, (fun i => X i ω) ∈ E := by
  let A := {ω | (fun i => X i ω) ∈ E}
  have T (m : ℕ) : MeasurableSet[observed X (Ici m)] A := by
    let _ : MeasurableSpace Ω := observed X (Ici m)
    let Y (ω : Ω) (i : ℕ) := if m ≤ i then X i ω else 0
    have d : Measurable[observed X (Ici m)] Y := by
      apply Measurable.of_eval
      intro i
      by_cases q : m ≤ i
      · simpa only [Y,ite_eq_left q] using observed_meas (X := X) (s := Ici m) (i := i) q
      simp only [Y,ite_eq_right q]
      exact measurable_const
    have e : A = Y ⁻¹' E := Set.ext fun ω =>
      same m _ _ (fun i q => by simp [Y,q])
    rw [e]
    exact me.preimage d
  have B : MeasurableSet[⨅ i, observed X (Ici i)] A :=
    MeasurableSpace.measurableSet_iInf.mpr T
  have D : MeasurableSet[⨆ i, observed X (Iio i)] A := by
    let _ : MeasurableSpace Ω := ⨆ i, observed X (Iio i)
    apply me.preimage
    apply Measurable.of_eval
    intro i
    exact (observed_meas (X := X) (s := Iio (i+1)) (i := i) (Nat.lt_succ_self _)).mono
      (le_iSup (fun j => observed X (Iio j)) (i+1)) le_rfl
  have MA : MeasurableSet A := observed_le h _ _ (T 0)
  have L := (indepSet_iff_measure_inter_eq_mul MA MA μ).mp
    ((tail_indep h ind).indepSet_of_measurableSet D B)
  rw [inter_self] at L
  have K : μ A = 1 := (ENNReal.mul_right_inj p.ne' (measure_ne_top μ A)).mp
    (by rw [mul_one];exact L.symm)
  exact (ae_iff.mpr (by rw [show {ω | (fun i => X i ω) ∉ E} = Aᶜ by rfl,
    prob_compl_eq_one_sub MA,K,tsub_self]))

end KiwiLean.S0009

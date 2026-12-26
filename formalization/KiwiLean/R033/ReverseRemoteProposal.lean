import KiwiLean.R033.ReverseFarGap
import KiwiLean.R033.ReverseFreshBoundary
import KiwiLean.R033.ReversePrefixLaw

/-! Compact proposals approximate the finite updates uniformly as the
left endpoint recedes. A remote suffix gap absorbs the replacement rows. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b
open scoped ENNReal Topology MeasureTheory

variable {m : ℕ}

def remotePrefix (m : ℕ) (s R : ℝ) : Set (ReverseHead m) :=
  {w | ∀ t ≤ s-R, reversePrefixRead t w ≤ exp ((t-s)/2)}

theorem remotePrefix_closed (m : ℕ) (s R : ℝ) : IsClosed (remotePrefix m s R) := by
  simp only [remotePrefix,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le
    (continuous_finsetSum _ (fun i _ => by fun_prop)) continuous_const

theorem eventual_remote {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {E : ℕ → Set Ω} (me : ∀ i, MeasurableSet (E i)) (mono : Antitone E)
    (out : ∀ᵐ z ∂P, ∃ i, z ∉ E i) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i in atTop, P (E i) ≤ ENNReal.ofReal ε := by
  have eq : P (⋂ i, E i) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    simpa only [mem_iInter, not_forall] using out
  have lim := tendsto_measure_iInter_atTop (μ:=P)
    (fun i => (me i).nullMeasurableSet) mono ⟨0,measure_ne_top P _⟩
  rw [eq] at lim
  exact lim.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr ep))

theorem remotePrefix_likely {γ : Measure (ReverseHead m)} [IsProbabilityMeasure γ]
    {s : ℝ} (small : ∀ᵐ w ∂γ, ∃ d : ℝ, w ∈ remotePrefix m s d)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, γ (remotePrefix m s i)ᶜ ≤ ENNReal.ofReal ε := by
  refine eventual_remote (fun i => (remotePrefix_closed ..).measurableSet.compl) ?_ ?_ ep
  · intro i j ij
    apply compl_subset_compl.mpr
    intro w hw t ht
    exact hw t (ht.trans (sub_le_sub_left (Nat.cast_le.mpr ij) _))
  · filter_upwards [small] with w hw
    obtain ⟨d,h⟩ := hw
    obtain ⟨i,hi⟩ := exists_nat_ge d
    exact ⟨i,fun outside => outside (fun t ht => h t (ht.trans (sub_le_sub_left hi _)))⟩

abbrev ReverseTrial (m : ℕ) := (ReverseHead m × ReverseHistory) × ReverseHead m

theorem limit_trial_tail (P : Measure (ReverseTrial m)) [IsFiniteMeasure P] (s hi : ℝ)
    (f : ℝ → ℝ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, P (prefixCandidate ⁻¹' (reverseAccept m (Icc (s-i) hi) f \
      reverseAccept m (Iic hi) f)) ≤ ENNReal.ofReal ε := by
  refine eventual_remote (fun i => prefixCandidate_meas
    ((reverseAccept_closed ..).measurableSet.diff (reverseAccept_closed ..).measurableSet)) ?_ ?_ ep
  · intro i j ij z h
    exact ⟨fun t ht => h.1 t ⟨(sub_le_sub_left (Nat.cast_le.mpr ij) _).trans ht.1,ht.2⟩,h.2⟩
  · apply ae_of_all
    intro z
    by_contra! h
    apply (h 0).2
    intro t ht
    obtain ⟨i,hi'⟩ := exists_nat_ge (s-t)
    exact (h i).1 t ⟨by linarith only [hi'],ht⟩

#print axioms limit_trial_tail
end KiwiLean.R033

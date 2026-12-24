import KiwiLean.P5a.DualVisit

/-! Exact finite skeleton events, not just lower bounds on cylinders. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter Finset
noncomputable section

variable {N : ℕ} {R : ℝ} {π : Measure Proposal} [IsProbabilityMeasure π]

def expand (w : Fin N → Bool) (k : ℕ) :=
  if h : k < N then w ⟨k,h⟩ else false

def signEvent (R : ℝ) (w : Fin N → Bool) : Set Tape := spells R N (expand w)

theorem measurable_signEvent (R : ℝ) (w : Fin N → Bool) : MeasurableSet (signEvent R w) :=
  MeasurableSet.iInter (measurable_matched R N (expand w))

theorem sign_unique (hr : 0 < R) {ω : Tape} (ht : ¬ active (path R N (time R N ω) ω))
    {u v : Fin N → Bool} (hu : ω ∈ signEvent R u) (hv : ω ∈ signEvent R v) : u = v := by
  funext k
  simpa [expand,k.isLt] using unique_word hr hu hv ht k.val k.isLt

theorem finite_signs (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (S : Finset (Fin N → Bool)) :
    (source π).real (⋃ w ∈ S, signEvent R w) = S.card * (1/2:ℝ)^N := by
  classical
  have hd : Set.Pairwise (S : Set (Fin N → Bool))
      (fun u v ↦ AEDisjoint (source π) (signEvent R u) (signEvent R v)) := by
    intro u _ v _ h
    change source π (signEvent R u ∩ signEvent R v) = 0
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [terminates hp hr N] with ω hw
    exact fun hh ↦ h (sign_unique hr (stopping hw).1 hh.1 hh.2)
  rw [measureReal_biUnion_finset₀ (s := S) (f := signEvent R) hd
    (fun w _ ↦ (measurable_signEvent R w).nullMeasurableSet)]
  simp [signEvent,word_probability hp hr]

theorem complete_words (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (N : ℕ) :
    ∀ᵐ ω ∂source π, ∃! w : Fin N → Bool, ω ∈ signEvent R w := by
  classical
  have h : (source π).real (⋃ w : Fin N → Bool, signEvent R w) = 1 := by
    have hh := finite_signs hp hr (univ : Finset (Fin N → Bool))
    simp [one_div] at hh
    exact hh
  have he : ∀ᵐ ω ∂source π, ω ∈ ⋃ w : Fin N → Bool, signEvent R w := by
    rw [ae_iff,← measureReal_eq_zero_iff]
    change (source π).real (⋃ w : Fin N → Bool, signEvent R w)ᶜ = 0
    rw [measureReal_compl (MeasurableSet.iUnion (measurable_signEvent R)),h,probReal_univ,sub_self]
  filter_upwards [he,terminates hp hr N] with ω hω hw
  obtain ⟨w,hh⟩ := Set.mem_iUnion.mp hω
  exact ⟨w,hh,fun _ hv ↦ sign_unique hr (stopping hw).1 hv hh⟩

#print axioms finite_signs
#print axioms complete_words
end
end KiwiLean.P5a.Crossing.Dual

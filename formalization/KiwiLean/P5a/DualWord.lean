import KiwiLean.P5a.DualBet
import KiwiLean.P5a.DualTime

/-! Full finite-word marginal on the skeleton of the coupled walk. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

def spells (R : ℝ) (N : ℕ) (w : ℕ → Bool) : Set Tape := ⋂ i, matched R N w i

variable {R : ℝ} {N : ℕ} {ω : Tape} {w : ℕ → Bool} {π : Measure Proposal}
  [IsProbabilityMeasure π]

theorem spells_iff : ω ∈ spells R N w ↔ ∀ i, good w (path R N i ω) (path R N (i+1) ω) := by
  rw [spells,Set.mem_iInter]
  constructor
  · intro h i
    exact (show ω ∈ matched R N w i ∩ {v | good w (path R N i v) (path R N (i+1) v)}
      from h (i+1)).2
  · intro h i
    induction i with
    | zero => exact Set.mem_univ _
    | succ i ih => exact ⟨ih,h i⟩

theorem terminal_match {i : ℕ} (h : ¬ active (path R N i ω)) :
    ω ∈ matched R N w i ↔ ω ∈ spells R N w := by
  refine ⟨fun hm ↦ spells_iff.mpr (fun n ↦ ?_), fun hw ↦ Set.mem_iInter.mp hw i⟩
  rcases le_or_gt i n with hn | hn
  · exact Or.inl (by rwa [frozen h hn])
  · clear h
    induction i with
    | zero => omega
    | succ i ih =>
      rw [matched] at hm
      rcases (Nat.lt_succ_iff.mp hn).eq_or_lt with he | he
      · subst i
        exact hm.2
      · exact ih hm.1 he

theorem terminal_bet {i : ℕ} (h : ¬ active (path R N i ω)) :
    bet R N w i ω = (spells R N w).indicator (fun _ ↦ (1:ℝ)) ω := by
  have hn : ¬ live (path R N i ω).2.1 := fun hh ↦ h (.inl hh)
  have he : (path R N i ω).2.2 = 0 := Nat.eq_zero_of_not_pos (fun hh ↦ h (.inr hh))
  have hh := terminal_match (w := w) h
  have hc : forecast w (path R N i ω) = 1 := by simp [forecast,hn,he]
  rw [bet,hc,mul_one,stake]
  by_cases hw : ω ∈ matched R N w i
  · rw [Set.indicator_of_mem hw,Set.indicator_of_mem (hh.mp hw)]
  · rw [Set.indicator_of_notMem hw,Set.indicator_of_notMem (mt hh.mpr hw)]

theorem word_probability (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (N : ℕ) (w : ℕ → Bool) :
    (source π).real (spells R N w) = (1/2:ℝ)^N := by
  have hm : MeasurableSet (spells R N w) := MeasurableSet.iInter (measurable_matched R N w)
  rw [← integral_indicator_one hm]
  have hl : ∀ᵐ ω ∂source π, Tendsto (fun n ↦ bet R N w n ω) atTop
      (𝓝 ((spells R N w).indicator (fun _ ↦ (1:ℝ)) ω)) := by
    filter_upwards [terminates hp hr N] with ω hw
    obtain ⟨i,hi⟩ := hw
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (terminal_bet (R := R) (N := N) (ω := ω) (w := w) (i := n) (by rwa [frozen hi hn])).symm
  have ht := tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall (fun n ↦ (measurable_bet R N w n).aestronglyMeasurable))
    ⟨1,Eventually.of_forall (fun n ↦ ae_of_all _ (bet_bound R N w n))⟩ hl
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n ↦ (bet_expectation R N w n hp hr).symm))

#print axioms word_probability
end
end KiwiLean.P5a.Crossing.Dual


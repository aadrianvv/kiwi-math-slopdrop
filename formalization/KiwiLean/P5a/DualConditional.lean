import KiwiLean.P5a.DualWord

/-! Conditional word forecast at any deterministic event index, tested
against an arbitrary event in the revealed prefix. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

variable {R : ℝ} {π : Measure Proposal} [IsProbabilityMeasure π]
  {E : Set Tape} {j : ℕ}

def Early (j : ℕ) (E : Set Tape) : Prop :=
  MeasurableSet E ∧ ∀ x y, (∀ n < j, x n = y n) → (x ∈ E ↔ y ∈ E)

theorem indicator_bet_bound (E : Set Tape) (R : ℝ) (N : ℕ) (w : ℕ → Bool) (i : ℕ) (ω : Tape) :
    ‖E.indicator (bet R N w i) ω‖ ≤ 1 := by
  by_cases h : ω ∈ E
  · rw [Set.indicator_of_mem h]; exact bet_bound R N w i ω
  · simp [h]

open Classical in
theorem early_expectation (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (N : ℕ) (w : ℕ → Bool)
    (hE : Early j E) {i : ℕ} (hji : j ≤ i) :
    (∫ ω, E.indicator (bet R N w i) ω ∂source π) =
      ∫ ω, E.indicator (bet R N w j) ω ∂source π := by
  classical
  induction i, hji using Nat.le_induction with
  | base => rfl
  | succ i hji ih =>
    let Y (ω : Tape) := (E.indicator (stake R N w i) ω, path R N i ω)
    have hy : Measurable Y := ((measurable_stake R N w i).indicator hE.1).prodMk (path_meas R N i)
    have hpre (x y : Tape) (h : ∀ j < i, x j = y j) : Y x = Y y := by
      have hh := matched_prefix R N w i x y h
      have hxy := hE.2 x y (fun n hn ↦ h n (hn.trans_le hji))
      by_cases hx : x ∈ E
      · by_cases hm : x ∈ matched R N w i
        · simp [Y,stake,hx,hxy.mp hx,hm,hh.mp hm,path_prefix R N i x y h]
        · simp [Y,stake,hx,hxy.mp hx,hm,mt hh.mpr hm,path_prefix R N i x y h]
      · simp [Y,hx,mt hxy.mpr hx,path_prefix R N i x y h]
    let S (z : ((ℝ × State) × Proposal) × ℝ) := z.1.1.2
    let T (z : ((ℝ × State) × Proposal) × ℝ) := evolve R (S z) z.1.2 z.2
    let f (z : ((ℝ × State) × Proposal) × ℝ) :=
      z.1.1.1 * (if good w (S z) (T z) then forecast w (T z) else 0)
    have hs : Measurable S := measurable_snd.comp (measurable_fst.comp measurable_fst)
    have ht : Measurable T :=
      measurable_evolve hs (measurable_snd.comp measurable_fst) measurable_snd
    have hf : Measurable f := (measurable_fst.comp (measurable_fst.comp measurable_fst)).mul
      (Measurable.ite (measurable_good w hs ht) ((measurable_forecast w).comp ht) measurable_const)
    have he : E.indicator (bet R N w (i+1)) =
        fun ω ↦ f ((Y ω,proposal i ω),toss i ω) := by
      funext ω
      by_cases hw : ω ∈ E
      · simp only [f,Y,T,S,Set.indicator_of_mem hw]
        exact bet_step R N w i ω
      · simp [f,Y,hw]
    have hint : Integrable (E.indicator (bet R N w (i+1))) (source π) :=
      (integrable_const 1).mono' ((measurable_bet R N w (i+1)).indicator hE.1).aestronglyMeasurable
        (ae_of_all _ (indicator_bet_bound E R N w (i+1)))
    rw [he] at hint ⊢
    rw [(fresh_integral (hy.prodMk (proposal_meas i)) (toss_meas i) (toss_law π i)
      (fresh_slot π i hy hpre).2 hf hint).2,← ih]
    apply integral_congr_ae
    filter_upwards [live_slot hp i] with ω hw
    dsimp only [f,Y,T,S]
    rw [integral_const_mul,forecast_step w hr hw]
    by_cases h : ω ∈ E <;> simp [h,bet]

theorem conditional_word (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (N : ℕ) (w : ℕ → Bool)
    (hE : Early j E) :
    (source π).real (E ∩ spells R N w) = ∫ ω, E.indicator (bet R N w j) ω ∂source π := by
  have hm : MeasurableSet (spells R N w) := MeasurableSet.iInter (measurable_matched R N w)
  rw [← integral_indicator_one (hE.1.inter hm)]
  have hl : ∀ᵐ ω ∂source π, Tendsto (fun n ↦ E.indicator (bet R N w n) ω) atTop
      (𝓝 ((E ∩ spells R N w).indicator (fun _ ↦ (1:ℝ)) ω)) := by
    filter_upwards [terminates hp hr N] with ω hw
    obtain ⟨i,hi⟩ := hw
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i] with n hn
    have hh := terminal_bet (R := R) (N := N) (ω := ω) (w := w) (i := n) (by rwa [frozen hi hn])
    by_cases h : ω ∈ E
    · rw [Set.indicator_of_mem h]
      by_cases hs : ω ∈ spells R N w
      · rw [Set.indicator_of_mem (show ω ∈ E ∩ spells R N w from ⟨h,hs⟩)]
        simpa [Set.indicator,hs] using hh.symm
      · rw [Set.indicator_of_notMem (show ω ∉ E ∩ spells R N w from fun hw => hs hw.2)]
        simpa [Set.indicator,hs] using hh.symm
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem
        (show ω ∉ E ∩ spells R N w from fun hw => h hw.1)]
  have ht := tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall (fun n ↦ ((measurable_bet R N w n).indicator hE.1).aestronglyMeasurable))
    ⟨1,Eventually.of_forall (fun n ↦ ae_of_all _ (indicator_bet_bound E R N w n))⟩ hl
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    ((eventually_ge_atTop j).mono fun _ hn ↦ (early_expectation hp hr N w hE hn).symm))

#print axioms conditional_word
end
end KiwiLean.P5a.Crossing.Dual

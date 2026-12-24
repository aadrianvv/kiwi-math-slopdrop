import KiwiLean.P5a.DualFair

/-! A bounded martingale giving the probability of every prescribed
skeleton word, including simultaneous hits of both barriers. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter
noncomputable section

variable {Ξ : Type*} [MeasurableSpace Ξ] {π : Measure Proposal} [IsProbabilityMeasure π]

theorem measurable_forecast (w : ℕ → Bool) : Measurable (forecast w) := by
  have hs : Measurable (id : State → State) := measurable_id
  have hi := hs.snd.snd
  have hw : MeasurableSet {s : State | w s.2.2 = true} :=
    (measurableSet_eq_fun (measurable_of_countable w) measurable_const).preimage hi
  exact ((measurable_of_countable (fun k : ℕ ↦ (1/2:ℝ)^k)).comp hi).mul
    (Measurable.ite (measurable_live hs.snd.fst)
      ((Measurable.ite hw hs.snd.fst.fst hs.snd.fst.snd).div
      (hs.snd.fst.fst.add hs.snd.fst.snd)) measurable_const)

theorem measurable_good (w : ℕ → Bool) {s z : Ξ → State}
    (hs : Measurable s) (hz : Measurable z) : MeasurableSet {ω | good w (s ω) (z ω)} := by
  have hw : MeasurableSet {ω | w (z ω).2.2 = true} :=
    (measurableSet_eq_fun (measurable_of_countable w) measurable_const).preimage hz.snd.snd
  exact (measurable_active hs).compl.union ((measurable_live hz.snd.fst).union
    (measurableSet_eq_fun (Measurable.ite hw hz.snd.fst.snd hz.snd.fst.fst) measurable_const))

def matched (R : ℝ) (N : ℕ) (w : ℕ → Bool) : ℕ → Set Tape
  | 0 => Set.univ
  | i+1 => matched R N w i ∩ {ω | good w (path R N i ω) (path R N (i+1) ω)}

def stake (R : ℝ) (N : ℕ) (w : ℕ → Bool) (i : ℕ) : Tape → ℝ :=
  (matched R N w i).indicator (fun _ ↦ 1)

def bet (R : ℝ) (N : ℕ) (w : ℕ → Bool) (i : ℕ) (ω : Tape) :=
  stake R N w i ω * forecast w (path R N i ω)

variable (R : ℝ) (N : ℕ) (w : ℕ → Bool) (i : ℕ)

theorem measurable_matched : MeasurableSet (matched R N w i) := by
  induction i with
  | zero => exact MeasurableSet.univ
  | succ i ih => exact ih.inter (measurable_good w (path_meas R N i) (path_meas R N (i+1)))

theorem matched_prefix (x y : Tape) (h : ∀ j < i, x j = y j) :
    x ∈ matched R N w i ↔ y ∈ matched R N w i := by
  induction i with
  | zero => exact iff_of_true (Set.mem_univ _) (Set.mem_univ _)
  | succ i ih =>
    have hp : ∀ j < i, x j = y j := fun j hj ↦ h j (by omega)
    simp only [matched,Set.mem_inter_iff,Set.mem_ofPred_eq,ih hp,
      path_prefix R N i x y hp,path_prefix R N (i+1) x y h]

theorem measurable_stake : Measurable (stake R N w i) :=
  measurable_const.indicator (measurable_matched R N w i)

theorem measurable_bet : Measurable (bet R N w i) :=
  (measurable_stake R N w i).mul ((measurable_forecast w).comp (path_meas R N i))

theorem bet_bound (ω : Tape) : ‖bet R N w i ω‖ ≤ 1 := by
  have hh := forecast_bound w (path R N i ω)
  by_cases hw : ω ∈ matched R N w i
  · simpa [bet,stake,hw,Real.norm_of_nonneg hh.1] using hh.2
  · simp [bet,stake,hw]

open Classical in
theorem bet_step (ω : Tape) :
    bet R N w (i+1) ω = stake R N w i ω *
      (if good w (path R N i ω) (path R N (i+1) ω) then
        forecast w (path R N (i+1) ω) else 0) := by
  by_cases h : ω ∈ matched R N w i <;>
    by_cases h' : good w (path R N i ω) (path R N (i+1) ω) <;> simp [bet,stake,matched,h,h']

open Classical in
theorem bet_expectation (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) :
    (∫ ω, bet R N w i ω ∂source π) = (1/2:ℝ)^N := by
  classical
  induction i with
  | zero => simp [bet,stake,matched,path,initial,forecast,live]
  | succ i ih =>
    let Y (ω : Tape) := (stake R N w i ω, path R N i ω)
    have hy : Measurable Y := (measurable_stake R N w i).prodMk (path_meas R N i)
    have hpre (x y : Tape) (h : ∀ j < i, x j = y j) : Y x = Y y := by
      have hh := matched_prefix R N w i x y h
      by_cases hw : x ∈ matched R N w i
      · simp [Y,stake,hw,hh.mp hw,path_prefix R N i x y h]
      · simp [Y,stake,hw,mt hh.mpr hw,path_prefix R N i x y h]
    let S (z : ((ℝ × State) × Proposal) × ℝ) := z.1.1.2
    let T (z : ((ℝ × State) × Proposal) × ℝ) := evolve R (S z) z.1.2 z.2
    let f (z : ((ℝ × State) × Proposal) × ℝ) :=
      z.1.1.1 * (if good w (S z) (T z) then forecast w (T z) else 0)
    have hs : Measurable S := measurable_snd.comp (measurable_fst.comp measurable_fst)
    have ht : Measurable T :=
      measurable_evolve hs (measurable_snd.comp measurable_fst) measurable_snd
    have hf : Measurable f := (measurable_fst.comp (measurable_fst.comp measurable_fst)).mul
      (Measurable.ite (measurable_good w hs ht) ((measurable_forecast w).comp ht) measurable_const)
    have he : bet R N w (i+1) =
        fun ω ↦ f ((Y ω,proposal i ω),toss i ω) := funext (bet_step R N w i)
    have hint : Integrable (bet R N w (i+1)) (source π) :=
      (integrable_const 1).mono' (measurable_bet R N w (i+1)).aestronglyMeasurable
        (ae_of_all _ (bet_bound R N w (i+1)))
    rw [he] at hint ⊢
    rw [(fresh_integral (hy.prodMk (proposal_meas i)) (toss_meas i) (toss_law π i)
      (fresh_slot π i hy hpre).2 hf hint).2,← ih]
    apply integral_congr_ae
    filter_upwards [live_slot hp i] with ω hw
    dsimp only [f,Y,T,S,bet]
    rw [integral_const_mul,forecast_step w hr hw]

#print axioms bet_expectation
end
end KiwiLean.P5a.Crossing.Dual

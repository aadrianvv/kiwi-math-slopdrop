import KiwiLean.P5a.LaunchTower

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

variable {w : ℕ → Bool} {J : Set ℝ}

/-- If the crossing is still live at the later time, no new sign has
yet been spent. This implication is pathwise and needs no conditioning. -/
theorem flight_preserves (hij : i ≤ j) (hc : (path R N i ω).2.2 ≤ k)
    (hj : flight k (path R N j ω)) (hw : ω ∈ matched R N w i) :
    ω ∈ matched R N w j := by
  induction j,hij using Nat.le_induction with
  | base => exact hw
  | succ j hij ih =>
    have hp := flight_prev ((counter_mono hij).trans hc)
      (show flight k (evolve R (path R N j ω) (proposal j ω) (toss j ω)) from hj)
    exact ⟨ih hp,Or.inr (Or.inl hj.2)⟩

theorem flight_forecast (hu : w k = true) (hs : flight k s) (hwidth : width R s) (hz : 0 ≤ offset R s) :
    (1/2:ℝ)^(k+1) ≤ forecast w s ∧ forecast w s ≤ (1/2:ℝ)^k := by
  have hd := add_pos hs.2.1 hs.2.2
  rw [offset,ite_eq_left hs.2] at hz
  have hw : s.2.1.1 + s.2.1.2 = 2*R := hwidth hs.2
  have hh : 1/2 ≤ share (w k) s.2.1 ∧ share (w k) s.2.1 ≤ 1 := by
    rw [share,hu,ite_eq_left rfl]
    exact ⟨(le_div_iff₀ hd).mpr (by linarith),
      (div_le_one hd).mpr (le_add_of_nonneg_right hs.2.2.le)⟩
  rw [forecast,ite_eq_left hs.2,hs.1,pow_succ]
  exact ⟨mul_le_mul_of_nonneg_left hh.1 (by positivity),
    mul_le_of_le_one_right (by positivity) hh.2⟩

theorem gated_integral {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {F : Set α} (hF : MeasurableSet F) {g : α → ℝ} (hg : Integrable g ν)
    {a b : ℝ} (hb : ∀ x ∈ F, a ≤ g x ∧ g x ≤ b) :
    a * ν.real F ≤ (∫ x, F.indicator g x ∂ν) ∧ (∫ x, F.indicator g x ∂ν) ≤ b * ν.real F := by
  have he (c : ℝ) : (∫ x, F.indicator (fun _ => c) x ∂ν) = c * ν.real F := by
    rw [integral_indicator_const _ hF,smul_eq_mul,mul_comm]
  rw [← he a,← he b]
  constructor
  · refine integral_mono ((integrable_const a).indicator hF) (hg.indicator hF) fun x => ?_
    by_cases h : x ∈ F
    · simpa only [indicator_of_mem h] using (hb x h).1
    · simp [h]
  · refine integral_mono (hg.indicator hF) ((integrable_const b).indicator hF) fun x => ?_
    by_cases h : x ∈ F
    · simpa only [indicator_of_mem h] using (hb x h).2
    · simp [h]

theorem signed_mass (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R)
    (hu : w k = true) (hE : Early j E)
    (hh : ∀ ω ∈ E, ω ∈ matched R N w j ∧ flight k (path R N j ω) ∧
      0 ≤ offset R (path R N j ω)) :
    (1/2:ℝ)^(k+1) * (source π).real E ≤ (source π).real (E ∩ spells R N w) ∧
      (source π).real (E ∩ spells R N w) ≤ (1/2:ℝ)^k * (source π).real E := by
  rw [conditional_word hp hr N w hE]
  have hi : Integrable (bet R N w j) (source π) :=
    (integrable_const 1).mono' (measurable_bet R N w j).aestronglyMeasurable
      (ae_of_all _ (bet_bound R N w j))
  refine gated_integral hE.1 hi fun ω hω => ?_
  obtain ⟨hm,hk,hz⟩ := hh ω hω
  rw [bet,stake,indicator_of_mem hm,one_mul]
  exact flight_forecast hu hk (path_width _ _ _ _) hz

theorem boundary_mass (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R)
    (w : ℕ → Bool) (hE : Early j E)
    (hh : ∀ ω ∈ E, ω ∈ matched R N w j ∧ boundary (path R N j ω) (k+1)) :
    (source π).real (E ∩ spells R N w) = (1/2:ℝ)^(k+1) * (source π).real E := by
  rw [conditional_word hp hr N w hE]
  have he (ω : Tape) : E.indicator (bet R N w j) ω =
      E.indicator (fun _ => (1/2:ℝ)^(k+1)) ω := by
    by_cases h : ω ∈ E
    · obtain ⟨hm,hb⟩ := hh ω h
      simp [bet,stake,h,hm,forecast,hb.1,hb.2]
    · simp [h]
  simp_rw [he]
  rw [integral_indicator_const _ hE.1,smul_eq_mul,mul_comm]

theorem hit_signed (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R)
    (hu : w k = true) (hJ : MeasurableSet J) (hpos : ∀ x ∈ J, 0 ≤ x)
    (hE : Early i E) (hh : ∀ ω ∈ E, ω ∈ matched R N w i ∧ (path R N i ω).2.2 ≤ k)
    (hij : i ≤ j) :
    (1/2:ℝ)^(k+1) * (source π).real (E ∩ hit R N k J j) ≤
      (source π).real ((E ∩ hit R N k J j) ∩ spells R N w) ∧
    (source π).real ((E ∩ hit R N k J j) ∩ spells R N w) ≤
      (1/2:ℝ)^k * (source π).real (E ∩ hit R N k J j) := by
  refine signed_mass hp hr hu (early_inter (early_later hE hij) (early_hit R N k hJ j)) ?_
  rintro ω ⟨he,hk,hz⟩
  exact ⟨flight_preserves hij (hh ω he).2 hk (hh ω he).1,hk,hpos _ hz⟩

end
end KiwiLean.P5a.Crossing.Dual.Launch
import KiwiLean.P5a.LaunchRelease

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

variable {M d : ℝ} {w : ℕ → Bool} {J : Set ℝ}

/-- The first event of a crossing, required to settle an observation at
distance at most d from its launch location. -/
def released (E : Set Tape) (R d : ℝ) (N k j : ℕ) :=
  E ∩ hit R N k (Icc (-d) d) (j+1)

theorem early_released (R d : ℝ) (N k : ℕ) (hE : Early j E) :
    Early (j+1) (released E R d N k j) :=
  early_inter (early_later hE (Nat.le_succ j)) (early_hit R N k measurableSet_Icc _)

theorem released_data (hE : ∀ ω ∈ E, ω ∈ matched R N w j)
    (h : ω ∈ released E R d N k j) :
    ω ∈ matched R N w (j+1) ∧ flight k (path R N (j+1) ω) ∧
    |offset R (path R N (j+1) ω)| ≤ d :=
  ⟨⟨hE _ h.1,Or.inr (Or.inl h.2.1.2)⟩,h.2.1,abs_le.mpr h.2.2⟩

theorem score_int (π : Measure Proposal) [IsProbabilityMeasure π]
    (R d : ℝ) (N k j : ℕ) :
    Integrable (fun ω => releaseScore π R d k (path R N j ω)) (source π) := by
  have hm : Measurable (releaseScore π R d k) :=
    (toss_measurable R d k).stronglyMeasurable.integral_prod_right'.measurable
  refine (integrable_const 1).mono' (hm.comp (path_meas R N j)).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  unfold releaseScore
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun p => ?_)).trans_eq
    (by simp)
  have hh := toss_bounds R d k (path R N j ω) p
  exact (Real.norm_of_nonneg hh.1).le.trans hh.2

theorem release_mass (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R)
    (hM : M ≤ d) (hd : d < R) (hE : Early j E)
    (hh : ∀ ω ∈ E, boundary (path R N j ω) (k+1) ∧ ready d (path R N j ω)) :
    π.real (near M) / 2 * (source π).real E ≤ (source π).real (released E R d N k j) := by
  let g := price R k ((Icc (-d) d).indicator 1)
  have he (ω : Tape) : (released E R d N k j).indicator (1 : Tape → ℝ) ω =
      E.indicator (fun x => g (path R N (j+1) x)) ω := by
    by_cases hw : ω ∈ E
    · by_cases hf : flight k (path R N (j+1) ω)
      · by_cases hz : offset R (path R N (j+1) ω) ∈ Icc (-d) d <;>
          simp [released,Set.indicator,hit,g,hw,hf,hz,price,-Set.mem_Icc]
      · simp [released,Set.indicator,hit,g,hw,hf,price]
    · simp [released,hw]
  rw [← integral_indicator_one (early_released R d N k hE).1]
  simp_rw [he]
  rw [event_step π R N hE (price_meas R k (test_bin measurableSet_Icc).1)
    (price_bound R k (test_bin measurableSet_Icc))]
  exact (gated_integral hE.1 (score_int π R d N k j)
    (fun ω hω => score_bound hM hd hr hp (hh ω hω).1 (hh ω hω).2)).1

/-- All one- and two-event estimates use the same test. -/
theorem hit_mass (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (hJ : MeasurableSet J)
    (hE : Early j E) (hh : ∀ ω ∈ E, flight k (path R N j ω))
    (m : ℕ) {a b : ℝ} (hb : ∀ ω ∈ E,
      a ≤ land π R m (J.indicator 1) (offset R (path R N j ω)) ∧
      land π R m (J.indicator 1) (offset R (path R N j ω)) ≤ b) :
    a * (source π).real E ≤ (source π).real (E ∩ hit R N k J (j+m)) ∧
      (source π).real (E ∩ hit R N k J (j+m)) ≤ b * (source π).real E := by
  rw [hit_tower hp hr hE (fun ω hω => (hh ω hω).1.le) m hJ]
  have hf := land_test hp (test_bin hJ) R m
  have hi : Integrable (fun ω => price R k (land π R m (J.indicator 1))
      (path R N j ω)) (source π) :=
    (integrable_const 1).mono' ((price_meas R k hf.1).comp (path_meas R N j)).aestronglyMeasurable
      (ae_of_all _ fun _ => price_bound R k hf _)
  refine gated_integral hE.1 hi fun ω hω => ?_
  rw [price,ite_eq_left (hh ω hω)]
  exact hb ω hω

def trial (E : Set Tape) (R d : ℝ) (N k j : ℕ) (w : ℕ → Bool) (J : Set ℝ) (m : ℕ) :=
  (released E R d N k j ∩ hit R N k J (j+1+m)) ∩ spells R N w

/-- Compare the selected hit to the mass of its selected launch,
without conditioning the observation tape on any future signs. -/
theorem trial_mass (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (hu : w k = true)
    (hJ : MeasurableSet J) (hpos : ∀ x ∈ J, 0 ≤ x)
    (hM : M ≤ d) (hd : d < R) (hE : Early j E)
    (hh : ∀ ω ∈ E, ω ∈ matched R N w j ∧ boundary (path R N j ω) (k+1) ∧ ready d (path R N j ω))
    (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : ∀ z, |z| ≤ d → a ≤ land π R m (J.indicator 1) z ∧ land π R m (J.indicator 1) z ≤ b) :
    a * (π.real (near M)/2) * (source π).real (E ∩ spells R N w) ≤
      (source π).real (trial E R d N k j w J m) ∧
    (source π).real (trial E R d N k j w J m) ≤
      2*b * (source π).real (E ∩ spells R N w) := by
  let F := released E R d N k j
  have he := early_released R d N k hE
  have hre := release_mass hp hr hM hd hE (fun ω hω => (hh ω hω).2)
  have hdata (ω : Tape) (hω : ω ∈ F) := released_data (fun x hx => (hh x hx).1) hω
  have ht := hit_mass hp hr hJ he (fun ω hω => (hdata ω hω).2.1) m
    (fun ω hω => hl _ (hdata ω hω).2.2)
  have hs := hit_signed hp hr hu hJ hpos he
    (fun ω hω => ⟨(hdata ω hω).1,(hdata ω hω).2.1.1.le⟩) (Nat.le_add_right _ m)
  have heq := boundary_mass hp hr w hE (fun ω hω => ⟨(hh ω hω).1,(hh ω hω).2.1⟩)
  rw [heq]
  have hf : (source π).real F ≤ (source π).real E := measureReal_mono inter_subset_left
  constructor
  · have H := (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hre ha).trans ht.1)
      (show 0 ≤ (1/2:ℝ)^(k+1) by positivity)).trans hs.1
    exact le_trans (le_of_eq (by ring)) H
  · have H := hs.2.trans (mul_le_mul_of_nonneg_left
      (ht.2.trans (mul_le_mul_of_nonneg_left hf hb)) (by positivity))
    exact H.trans_eq (by rw [pow_succ]; ring)

end
end KiwiLean.P5a.Crossing.Dual.Launch
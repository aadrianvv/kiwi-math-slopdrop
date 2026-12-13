module

public import KiwiLean.P16a.TiltedCoverPartial

/-! Covering large prime tails using the tilted selection probabilities. -/

@[expose] public section
namespace KiwiLean.P16a.Tilted
open Filter Real Finset

theorem probability {L d : ℝ} {r p : ℕ} (hd : 1 ≤ d)
    (hp : exp (d+10000) < (p:ℝ)) : weight L d r p ∈ Set.Icc (0:ℝ) 1 := by
  have hc : 0 ≤ penalty L d r := by
    unfold penalty
    split
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (log_nonneg hd)
  have he : 0 ≤ |log p-L/r|/(16*r) := by positivity
  have hp' := (exp_pos _).trans hp
  unfold weight
  exact ⟨by positivity, (div_le_one hp').mpr
    ((exp_le_exp.mpr (by linarith only [hc,he])).trans hp.le)⟩

/-- Cover at least half the indices by small reservoirs, each of which
also contains every prime below the cutoff. The reference X may be chosen independently of n. -/
theorem cover_at {ι : Type*} :
    ∀ᶠ n : ℕ in atTop, ∀ (d X : ℝ) (r : ℕ),
      let L := log n
      let J := log L
      let w := d+10000
      let M := reserve d
      J/2 ≤ d → d ≤ L → 3 ≤ r →
      ∀ (E : Finset ι) (T : ι → Finset ℕ) (q : ℝ),
        (∀ i ∈ E, T i ⊆ Nat.primesLE n) →
        (∀ i ∈ E, ∀ p ∈ T i, exp w < (p:ℝ)) →
        (∀ i ∈ E, (T i).card ≤ M) → 0 < q → q ≤ 1 →
        (∀ i ∈ E, q ≤ ∏ p ∈ T i, weight X d r p) →
        ∃ F ⊆ E, E.card ≤ 2*F.card ∧ ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ 10/q ∧
          ∃ (c : ι → Fin k) (tail : Fin k → Finset ℕ), (∀ j, (tail j).card ≤ 5*M) ∧
            ∀ i ∈ F, T i ∪ Nat.primesLE ⌊exp w⌋₊ ⊆ tail (c i) := by
  have ht := tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [tilted_mean_at, ht.eventually_ge_atTop 2] with n hm hj d X r
  change 2 ≤ log (log n) at hj
  dsimp only
  intro hd hd' hr E T q hT hbig hs hq hq' hl
  obtain ⟨hw,hprime⟩ := hm d X r hd hd' hr
  have hd1 : 1 ≤ d := by linarith
  let V := (Nat.primesLE n).filter fun p : ℕ => exp (d+10000) < (p:ℝ)
  let W := Nat.primesLE ⌊exp (d+10000)⌋₊
  have hV (i) (hi : i ∈ E) : T i ⊆ V :=
    fun p hp => mem_filter.mpr ⟨hT i hi hp,hbig i hi p hp⟩
  have hprob (p) (hp : p ∈ V) : weight X d r p ∈ Set.Icc (0:ℝ) 1 :=
    probability hd1 (mem_filter.mp hp).2
  have hmean : ∑ p ∈ V, weight X d r p ≤ reserve d := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
      (hw.trans (Nat.le_ceil _))
    intro p _ _
    unfold weight
    positivity
  have hW : W.card ≤ reserve d := by
    unfold W
    rw [Nat.primesLE_card_eq_primeCounting]
    exact Nat.cast_le.mp (hprime.trans (Nat.le_ceil _))
  obtain ⟨F,hF,hc,k,hk,hk',c,U,hU,hcov⟩ := partial_cover hprob hmean hV hs hq hq' hl
  refine ⟨F,hF,hc,k,hk,hk',c,fun j => U j ∪ W,?_,fun i hi =>
    union_subset_union (hcov i hi) Subset.rfl⟩
  intro j
  exact (card_union_le _ _).trans (by have := hU j; omega)

/-- Cover at least half the indices by small reservoirs, each of which
also contains every prime below the cutoff. -/
theorem cover {ι : Type*} :
    ∀ᶠ n : ℕ in atTop, ∀ (d : ℝ) (r : ℕ),
      let L := log n
      let J := log L
      let w := d+10000
      let M := reserve d
      J/2 ≤ d → d ≤ L → 3 ≤ r →
      ∀ (E : Finset ι) (T : ι → Finset ℕ) (q : ℝ),
        (∀ i ∈ E, T i ⊆ Nat.primesLE n) →
        (∀ i ∈ E, ∀ p ∈ T i, exp w < (p:ℝ)) →
        (∀ i ∈ E, (T i).card ≤ M) → 0 < q → q ≤ 1 →
        (∀ i ∈ E, q ≤ ∏ p ∈ T i, weight L d r p) →
        ∃ F ⊆ E, E.card ≤ 2*F.card ∧ ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ 10/q ∧
          ∃ (c : ι → Fin k) (tail : Fin k → Finset ℕ), (∀ j, (tail j).card ≤ 5*M) ∧
            ∀ i ∈ F, T i ∪ Nat.primesLE ⌊exp w⌋₊ ⊆ tail (c i) := by
  filter_upwards [cover_at (ι := ι)] with n h d r
  exact h d (log n) r

end KiwiLean.P16a.Tilted

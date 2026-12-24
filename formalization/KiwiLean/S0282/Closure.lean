module

public import KiwiLean.S0282.Growth

@[expose] public section

namespace KiwiLean.S0282

open Filter Topology
open scoped BigOperators Pointwise

noncomputable section

set_option linter.constructorNameAsVariable false in
theorem s0282_ranked_closure :
    ∃ A S : ℕ → Finset ℤ,
      (∀ k, S k ⊆ A k + A k) ∧
      (∀ k x z u, x ∈ A k → z ∈ A k → u ∈ A k → x + z = 2 * u → x = u ∧ u = z) ∧
      (∀ k x z u, x ∈ S k → z ∈ S k → u ∈ S k → x + z = 2 * u → x = u ∧ u = z) ∧
      Tendsto (fun k ↦ (A k).card) atTop atTop ∧
      Tendsto (fun k ↦ (integerWeightedMass (A k) (S k) : ℝ) / (A k).card ^ 2)
        atTop (nhds 1) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ k, ((A k + A k).card : ℝ) ≤ (A k).card *
        Real.exp (C * (Real.log (A k).card / Real.log (Real.log (A k).card))) := by
  refine ⟨seqA, seqS, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    simpa only [seqA, seqS] using seqS_subset_sumset k
  · intro k x z u hx hz hu he
    with_reducible exact seqA_threeAP (k := k) (x := x) (z := z) (u := u) hx hz hu he
  · intro k x z u hx hz hu he
    with_reducible exact seqS_threeAP (k := k) (x := x) (z := z) (u := u) hx hz hu he
  · apply seqN_tendsto_atTop.congr'
    filter_upwards [] with k
    rfl
  · apply seqMass_tendsto_one.congr'
    filter_upwards [] with k
    rfl
  · refine ⟨12 * Real.log 5, mul_pos (by norm_num) (Real.log_pos (by norm_num)), ?_⟩
    intro k
    simpa only [seqA, seqN, explicitN] using seq_sumset_exp_bound k

lemma seqMass_eventually_gt {ε : ℝ} (hε : ε < 1) : ∀ᶠ k in atTop, ε < seqMass k :=
  (tendsto_order.1 seqMass_tendsto_one).1 ε hε

lemma seqLogN_tendsto_atTop : Tendsto (fun k ↦ Real.log (seqN k)) atTop atTop := by
  have hcast : Tendsto (fun k ↦ (seqN k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.2 seqN_tendsto_atTop
  have h := Real.tendsto_log_atTop.comp hcast
  simpa only [Function.comp_def] using h

lemma seqLogLogN_tendsto_atTop :
    Tendsto (fun k ↦ Real.log (Real.log (seqN k))) atTop atTop := by
  have h := Real.tendsto_log_atTop.comp seqLogN_tendsto_atTop
  simpa only [Function.comp_def] using h

lemma seq_sumset_rpow_eventually {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ((seqA k + seqA k).card : ℝ) ≤ (seqN k : ℝ) ^ (1 + δ) := by
  have hev := (seqLogLogN_tendsto_atTop.const_mul_atTop hδ).eventually_gt_atTop
    (12 * Real.log 5)
  filter_upwards [hev] with k hk
  have hnpos : (0 : ℝ) < (seqN k : ℝ) := by exact_mod_cast seqN_pos k
  have hLpos := seq_logN_pos k
  have hLLpos := seq_logLogN_pos k
  have hexp : Real.exp (12 * Real.log 5 *
      (Real.log (seqN k) / Real.log (Real.log (seqN k)))) ≤
      Real.exp (Real.log (seqN k) * δ) := by
    apply Real.exp_le_exp.2
    rw [show 12 * Real.log 5 * (Real.log (seqN k) / Real.log (Real.log (seqN k))) =
      (12 * Real.log 5 * Real.log (seqN k)) / Real.log (Real.log (seqN k)) by ring]
    apply (div_le_iff₀ hLLpos).2
    have hmul := mul_le_mul_of_nonneg_left hk.le hLpos.le
    nlinarith
  calc
    ((seqA k + seqA k).card : ℝ) ≤ (seqN k : ℝ) * Real.exp (12 * Real.log 5 *
        (Real.log (seqN k) / Real.log (Real.log (seqN k)))) := seq_sumset_exp_bound k
    _ ≤ (seqN k : ℝ) * Real.exp (Real.log (seqN k) * δ) :=
      mul_le_mul_of_nonneg_left hexp hnpos.le
    _ = (seqN k : ℝ) ^ (1 + δ) := by
      rw [Real.rpow_add hnpos, Real.rpow_one, Real.rpow_def_of_pos hnpos]

lemma seq_counterexample_eventually {ε δ : ℝ} (hε : ε < 1) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ε < seqMass k ∧
      ((seqA k + seqA k).card : ℝ) ≤ (seqN k : ℝ) ^ (1 + δ) :=
  (seqMass_eventually_gt hε).and (seq_sumset_rpow_eventually hδ)

end

end KiwiLean.S0282

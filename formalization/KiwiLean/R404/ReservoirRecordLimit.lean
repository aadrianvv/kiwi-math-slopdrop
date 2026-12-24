import KiwiLean.R404.ReservoirRecordTilt
import KiwiLean.R404.ReservoirScaleBound

/-! Section 9 from ordinary per-record inputs. The laws are probability
measures on the actual integer volumes; no CLT, tilted law or cost
inequality is supplied as a hypothesis. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Complex Finset
open scoped ENNReal BigOperators Topology

namespace KiwiLean.R404
variable {ι : ℕ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (P : ∀ k, ι k → Measure ℕ) [∀ k i, IsProbabilityMeasure (P k i)]

set_option maxHeartbeats 600000 in
theorem reservoir_original_atom_lower_of_records
    (n : ℕ → ℕ) (L : ℕ → ℝ) (a : ∀ k, ι k) (tail : ∀ k, ι k → Set ℕ)
    (g : ℝ → ℝ) (hg : Integrable g volume) {α β B : ℝ} {δ : ℝ≥0∞}
    (hα : 0 < α) (hβ : 0 < β) (hβ1 : β ≤ 1) (hB : 0 ≤ B)
    (hδ : δ ≠ 0) (hL : ∀ k, 0 < L k) (hπ : ∀ k, 1 ≤ Real.pi * L k)
    (hcard : ∀ k, Fintype.card (ι k) = k+1)
    (hTail : ∀ k i, i ≠ a k → δ ≤ P k i (tail k i))
    (h1 : ∀ k i, Integrable (fun j : ℕ => (j:ℝ)) (P k i))
    (h4 : ∀ k i, Integrable (fun j : ℕ => ((j:ℝ)/L k)^4) (P k i))
    (hFourth : ∀ k, (∑ i, ∫ j : ℕ, ((j:ℝ)/L k)^4 ∂P k i) ≤ B*(Fintype.card (ι k):ℝ))
    (hstart : ∀ k, (∑ i, ∫ j : ℕ, (j:ℝ) ∂P k i) ≤ (n k:ℝ))
    (hend : ∀ k, (n k:ℝ) ≤ ∑ i, keptReservoirMean (a k)
      (fun i => ∫ j : ℕ, (j:ℝ) ∂P k i)
      (fun i => ∫ j : ℕ, (j:ℝ) ∂ProbabilityTheory.cond (P k i) (tail k i)) (1/2) i)
    (hNear : ∀ k i u c, |u| ≤ 1 →
      ‖centeredPhaseMean (P k i) (u/L k) c‖ ≤ 1 - α*u^2)
    (hFar : ∀ k i u c, i ≠ a k → 1 ≤ |u| → |u| ≤ Real.pi*L k →
      ‖centeredPhaseMean (P k i) (u/L k) c‖ ≤ 1-β)
    (hRetain : ∀ k u c, 1 ≤ |u| → |u| ≤ Real.pi*L k →
      ‖centeredPhaseMean (P k (a k)) (u/L k) c‖ ≤ ‖g u‖) :
    let D := (1+δ⁻¹).toReal
    ∀ᶠ k : ℕ in atTop, Real.sqrt (2*Real.pi) /
      (4*Real.pi * (Real.sqrt ((1+16*D*B)*((k:ℝ)+1)) * L k) * D^k) ≤
        reservoirProductMass (P k) (n k) := by
  classical
  let D := (1+δ⁻¹).toReal
  let B' := 16*D*B
  have hdFin : 1+δ⁻¹ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr hδ⟩
  have hd : 0 < D := ENNReal.toReal_pos (by simp) hdFin
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  have htail0 (k : ℕ) (i : ι k) (hi : i ≠ a k) : P k i (tail k i) ≠ 0 :=
    ne_of_gt ((pos_iff_ne_zero.mpr hδ).trans_le (hTail k i hi))
  have hExists (k : ℕ) := exists_actual_reservoir_mean_tilt (P k) (a k) (tail k)
    (fun j : ℕ => (j:ℝ)) (W := 0) (target := (n k:ℝ)) (h1 k) (htail0 k)
    (by simpa only [zero_add] using hstart k) (by simpa only [zero_add] using hend k)
  choose t ht0 ht1 hProb hMean hAnchor using hExists
  let Q (k : ℕ) := reservoirChoice (P k) (a k) (tail k) (t k)
  have instQ (k : ℕ) (i : ι k) : IsProbabilityMeasure (Q k i) := hProb k i
  have hAn (k : ℕ) : Q k (a k) = P k (a k) := hAnchor k
  let c (k : ℕ) (i : ι k) := ∫ j : ℕ, (j:ℝ) ∂Q k i
  have hQ (k : ℕ) (i : ι k) (hi : i ≠ a k) :
      Q k i = tiltedReservoir (P k i) (tail k i) (ENNReal.ofReal (t k)) := by
    simp [Q,reservoirChoice,hi]
  have hBuds (k : ℕ) := tilted_reservoir_fourth_budget (P k) (Q k) (a k) (tail k)
    (hL k) ((ht1 k).trans (by norm_num)) hδ (hTail k) (hAnchor k) (hQ k) (h4 k) (hFourth k)
  have hc4 (k : ℕ) (i : ι k) : Integrable (fun j : ℕ =>
      (normalizedDeviation (c k i) (L k) j)^4) (Q k i) := (hBuds k).2.1 i
  have h4sum (k : ℕ) : (∑ i, ∫ j : ℕ, (normalizedDeviation (c k i) (L k) j)^4 ∂Q k i) ≤
      B'*(Fintype.card (ι k):ℝ) := by
    refine (hBuds k).2.2.trans_eq ?_
    dsimp [D,B']; ring
  have hN (k : ℕ) (i : ι k) (u : ℝ) (hu : |u| ≤ 1) :
      ‖centeredPhaseMean (Q k i) (u/L k) (c k i)‖ ≤ 1 - (α/2)*u^2 := by
    by_cases hi : i=a k
    · subst i
      rw [hAn k]
      exact (hNear k _ _ _ hu).trans (by nlinarith only [mul_nonneg hα.le (sq_nonneg u)])
    · rw [hQ k i hi]
      exact (norm_tilted_centeredPhase_le_of_gap _ _ (htail0 k i hi) (ht0 k) (ht1 k)
        (mul_nonneg hα.le (sq_nonneg u)) (hNear k i _ _ hu)).trans_eq (by ring)
  have hF (k : ℕ) (i : ι k) (u : ℝ) (hi : i ≠ a k) (hu : 1 ≤ |u|) (hU : |u| ≤ Real.pi*L k) :
      ‖centeredPhaseMean (Q k i) (u/L k) (c k i)‖ ≤ 1-β/2 := by
    rw [hQ k i hi]
    exact norm_tilted_centeredPhase_le_of_gap _ _ (htail0 k i hi) (ht0 k) (ht1 k)
      hβ.le (hFar k i _ _ hi hu hU)
  have hR (k : ℕ) (u : ℝ) (hu : 1 ≤ |u|) (hU : |u| ≤ Real.pi*L k) :
      ‖centeredPhaseMean (Q k (a k)) (u/L k) (c k (a k))‖ ≤ ‖g u‖ := by
    rw [hAn k]
    exact hRetain k _ _ hu hU
  have hm (k : ℕ) : ∑ i,c k i = (n k:ℝ) := by simpa only [zero_add] using hMean k
  let s := reservoirArrayScale Q c L
  have hs (k : ℕ) : 0 < s k := by
    have : Nonempty (ι k) := ⟨a k⟩
    exact reservoirArrayScale_pos Q c L k (by positivity : 0 < α/2) (hc4 k)
      (fun i => by simpa using hN k i 1 (by norm_num))
  have hLlt := reservoir_scaled_mass_of_fourth_moments Q c n L a g hg
    (by positivity : 0 < α/2) (show 0 ≤ 1-β/2 by linarith)
    (show 1-β/2 < 1 by linarith) hB' hL hπ hcard hN hF hR hm (fun k => (hBuds k).1) hc4 h4sum
  have hLower := eventually_positive_from_scaled_reservoir_limit
    (fun k => reservoirProductMass (Q k) (n k)) (fun k => s k * L k)
    (fun k => mul_pos (hs k) (hL k)) hLlt
  dsimp only
  change ∀ᶠ k : ℕ in atTop, _ ≤ reservoirProductMass (P k) (n k)
  filter_upwards [hLower] with k hk
  have htOne : t k ≤ (1:ℝ) := (ht1 k).trans (by norm_num)
  have hCost := original_atom_ge_of_retained_tilt (P k) (Q k) (a k) (tail k)
    (show ENNReal.ofReal (t k) ≤ 1 by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal htOne)
    hδ (hTail k) (hAnchor k) (hQ k) (n k)
  rw [hcard,Nat.add_sub_cancel] at hCost
  have hsq := reservoirArrayScale_sq_upper Q c L k (hc4 k) (h4sum k)
  have hsle : s k ≤ Real.sqrt ((1+B')*((k:ℝ)+1)) := by
    rw [hcard,Nat.cast_add,Nat.cast_one] at hsq
    change (s k)^2 ≤ _ at hsq
    simpa only [Real.sqrt_sq (hs k).le] using Real.sqrt_le_sqrt hsq
  have hz : 0 < Real.sqrt ((1+B')*((k:ℝ)+1)) := (hs k).trans_le hsle
  have hbase : 0 < 4*Real.pi*(s k*L k) := mul_pos (by positivity) (mul_pos (hs k) (hL k))
  have hden : 0 < 4*Real.pi*(Real.sqrt ((1+B')*((k:ℝ)+1))*L k)*D^k :=
    mul_pos (mul_pos (by positivity) (mul_pos hz (hL k))) (pow_pos hd _)
  apply (div_le_iff₀ hden).2
  have hn := (div_le_iff₀ hbase).mp (hk.trans hCost)
  refine hn.trans ?_
  have hmass : 0 ≤ reservoirProductMass (P k) (n k) := ENNReal.toReal_nonneg
  have hDk : 0 ≤ D^k := (pow_pos hd k).le
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsle (hL k).le)
      (by positivity : 0 ≤ 4*Real.pi)) (mul_nonneg hDk hmass)
  convert h using 1 <;> ring

#print axioms reservoir_original_atom_lower_of_records

end KiwiLean.R404

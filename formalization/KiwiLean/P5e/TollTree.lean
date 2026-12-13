import KiwiLean.P5e.Lineage

/-! A geometric shell sum in place of exponential Markov. It applies
to outer-probability thresholds, charging sibling pieces only. -/
namespace KiwiLean.P5e.Split
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} [IsProbabilityMeasure μ] {q : ℕ}
  {child : Fin q → α → α} {other : Fin q → α → β}
  (D : ∀ i, Split μ (child i) (other i)) (S : ℕ → Set α)

def large : ℕ → ℕ → Set α
  | 0, k => S k
  | n+1, k => ⋃ i, ⋃ j ∈ range (k+1),
      (D i).outside (S j) ∩ child i ⁻¹' large n (k-j)

def rate (q : ℕ) (C r : ℝ) := q * C * (1-r)⁻¹

variable {C r : ℝ} (hc : 0 ≤ C) (hr : 0 < r) (hu : r < 1)
  (hs : ∀ m : ℕ, μ.real (S m) ≤ C*r^(2*m))
include hc hr hu hs

theorem large_le (n k : ℕ) :
    μ.real (large D S n k) ≤ C * rate q C r ^ n * r^k := by
  have ha : 0 ≤ rate q C r := by
    have := sub_pos.mpr hu
    unfold rate
    positivity
  induction n generalizing k with
  | zero =>
    rw [large,pow_zero,mul_one]
    exact (hs k).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr.le hu.le (by omega)) hc)
  | succ n ih =>
    let W := C * (C * rate q C r ^ n) * r^k
    have hw : 0 ≤ W := by unfold W; positivity
    rw [large]
    refine (measureReal_iUnion_fintype_le _).trans (le_trans
      (b := ∑ _i : Fin q, W*(1-r)⁻¹) ?_ ?_)
    · refine sum_le_sum fun i _ ↦ (measureReal_biUnion_finset_le _ _).trans ?_
      refine le_trans (b := ∑ j ∈ range (k+1), W*r^j) ?_ ?_
      · refine sum_le_sum fun j hj ↦ ((D i).outside_child _ _).trans ?_
        have hle : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
        refine (mul_le_mul (hs j) (ih (k-j)) measureReal_nonneg (by positivity)).trans_eq ?_
        unfold W
        rw [mul_mul_mul_comm C (r^(2*j)),← pow_add,
          show 2*j+(k-j) = k+j by omega,pow_add,← mul_assoc]
      · rw [← mul_sum]
        have hg := summable_geometric_of_lt_one hr.le hu
        refine mul_le_mul_of_nonneg_left ?_ hw
        exact (hg.sum_le_tsum _ (fun j _ ↦ pow_nonneg hr.le j)).trans_eq
          (tsum_geometric_of_lt_one hr.le hu)
    · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]
      unfold W rate
      exact le_of_eq (by ring)

theorem eventual_small :
    ∃ K : ℕ, 0 < K ∧ ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ large D S n (K*n) := by
  have ht : Tendsto (fun j : ℕ ↦ rate q C r * r^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hu).const_mul (rate q C r)
  obtain ⟨K,hK,hp⟩ := ((ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).and
    (eventually_gt_atTop 0)).exists
  refine ⟨K,hp,ae_eventually_notMem ?_⟩
  have ha : 0 ≤ rate q C r := by
    have := sub_pos.mpr hu
    unfold rate
    positivity
  have hi (n : ℕ) : μ (large D S n (K*n)) ≤ ENNReal.ofReal (C * (1/2:ℝ)^n) := by
    have he := large_le D S hc hr hu hs n (K*n)
    rw [pow_mul,mul_assoc,← mul_pow] at he
    have hh := ENNReal.ofReal_le_ofReal (he.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hK.le n) hc))
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] at hh
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hi)
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left C
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hg]
  exact ENNReal.ofReal_ne_top

#print axioms eventual_small
end
end KiwiLean.P5e.Split
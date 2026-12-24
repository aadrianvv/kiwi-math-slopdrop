module

public import KiwiLean.P5a.DyadicRefineSum
public import KiwiLean.P5a.DyadicRefineVariance

/-! # The whole refinement estimate (13) for the actual rounded policy -/

@[expose] public section
namespace KiwiLean.P5a
open Real Finset MeasureTheory ClockGrid SparseReplay
open scoped BigOperators

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    {d n m i : ℕ} {B C c : ℝ}

private theorem ladder_telescope {R : ℝ} (hR : 1 ≤ R) (hu : R ≤ (2:ℝ)^i)
    (a : ClockNode m → ℝ) (T : ℝ → ClockNode m → ℝ) (b : ℕ → ℝ)
    (hstep : ∀ j < i,
      |∑ p, a p * (T (precision R (j+1)) p - T (precision R j) p)| / (2:ℝ)^m ≤ b j) :
    |(𝔼 p, a p * T 1 p) - (𝔼 p, a p * T R p)| ≤ ∑ j ∈ range i, b j := by
  let f := fun j => 𝔼 p, a p * T (precision R j) p
  have hh (j) (hj : j ∈ range i) : |f (j+1)-f j| ≤ b j := by
    unfold f
    rw [← expect_sub_distrib,expect_eq_sum_div_card,card_univ,SparseGrid.card_clockNode,
      Nat.cast_pow,Nat.cast_ofNat,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^m)]
    simpa only [mul_sub] using hstep j (mem_range.mp hj)
  have he := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hh)
  rw [sum_range_sub] at he
  simpa only [f,precision_last hu,precision_first hR] using he

noncomputable def SparseReplay.refineBound (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (c B C : ℝ) :=
  refineSumConstant (refineConstant (1 + ∫ x, X 0 x ^ 2 ∂μ) c B) C

theorem ClockLaw.ladder_estimate (h : ClockLaw X μ) (hn : 2 ≤ n) (hn' : n ≤ (2^d)^2)
    (hM : clockMass μ X < log n) (hL : 1 ≤ log n)
    (hm : start (log n) ≤ m+1) (hd : m+1 < d)
    (hN : log n ≤ (2:ℝ)^(m+1))
    (hr : (log n)^(3/2:ℝ) ≤ (2:ℝ)^i) (hl : 1 ≤ log (2*(2:ℝ)^i))
    (hsmall : 48 * √(√((2:ℝ)^i) * log (2*(2:ℝ)^i)^4) * log (2*(2:ℝ)^i)^2 ≤
      ((2:ℝ)^i)^(1/3:ℝ))
    (hc : 1 ≤ c) (hC : ∀ x, clock μ (X 0) x ≤ c/2) (h₀ : 0 ≤ C) (hB : 0 ≤ B) (r : ℤ) :
    ∃ E : Set Ω, μ.real E ≤ i * (1/(n:ℝ)^10) ∧ ∀ ω ∉ E,
      let ρ := (2:ℝ)^i
      let K := clock μ (X 0)
      let W := walk (sample X ω)
      VarianceInputs μ (X 0) W n r d ρ B →
      ChargesAt K W n r d ρ c C → occupation K W n r (2^d) / (2:ℝ)^d ≤ ρ →
      ∀ z, IsSchedule r (2^d) z →
        let D := density K W z n r d
        let a := fun p => clockWeight ρ (rounded ρ (D (m+1) p))
        let A := codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) (m+1)
        let T := fun s => comparisonTree μ (X 0) W z n r d (c*s) (m+1)
        |(𝔼 p, a p * T 1 p) - (𝔼 p, a p * T (ρ^(2/3:ℝ)) p)| ≤
          refineBound μ X c B C * ρ^(1/3:ℝ) * √A := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hK := clock_nonneg (h.square.integrable (by norm_num)) h.centered
  let ρ := (2:ℝ)^i
  let R := ρ^(2/3:ℝ)
  have hρ : 1 ≤ ρ := one_le_pow₀ (by norm_num)
  have hR : 1 ≤ R := one_le_rpow hρ (by norm_num)
  have hR' : R ≤ (2:ℝ)^i := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hρ (by norm_num : (2/3:ℝ) ≤ 1)
  choose E hE he using fun j : ℕ =>
    h.refine_radius hn hn' hM (zero_lt_one.trans_le hL) hm hd hρ hr hc hC h₀
      (precision_ge_one R (j+1)) (precision_antitone (zero_le_one.trans hR) (Nat.le_succ j))
      (precision_upper hR j) r
  refine ⟨⋃ j ∈ range i, E j,?_,?_⟩
  · refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum fun j _ => hE j).trans ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
  intro ω hω ρ' K W hvar hcharge hocc z hz D a A T
  have hD : ∀ l p, 0 ≤ D l p := density_nonneg hK
  have hmean (l) : (𝔼 p, D l p) ≤ ρ := (density_mean_le hK hz l).trans hocc
  let F := refineConstant (1 + ∫ x, X 0 x ^ 2 ∂μ) c B
  have hy : 0 ≤ ∫ x, X 0 x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hF : 0 ≤ F := refineConstant_nonneg (by positivity) (zero_le_one.trans hc) hB
  have hA : 1 ≤ A := DensityCode.factor_ge_one (zero_lt_one.trans_le hρ) hD hmean (m+1)
  have ha := factor_log_bound hρ hD hmean (m+1)
  have hs := refine_rate_sum (i := i) (D := D) h₀ hF (show ρ = (2:ℝ)^i from rfl) hl
    (zero_le_one.trans hL) hN hA ha hsmall
  refine le_trans (ladder_telescope hR hR' a T _ ?_) hs
  intro j hj
  have hv := refinement_frozen h.square h.centered h.near hc hC hρ hB hvar hm hd hz j
  have ht := he j ω (fun h' => hω (Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr hj,h'⟩))
    hcharge hocc z hz _ (by positivity : 0 ≤ F *
      (√ρ * log (2*ρ)^4 + (ρ^(1/3:ℝ))^2*(1/2:ℝ)^j + 1)) hv
  simpa only [weights,mem_univ,ite_true] using ht

end KiwiLean.P5a

module

public import KiwiLean.P5a.DyadicSparse
public import KiwiLean.P5a.MovingJoint

/-! # Frozen variance in the units of the dyadic sparse sum

The selected split imbalances are at most twice the group threshold.
The sum of subinterval errors is paid at full level cost, independent
of the group's cardinality. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Real Finset MeasureTheory ClockGrid SparseGrid

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}
    {d n m : ℕ} {r : ℤ} {ρ B c : ℝ} {S : ℕ → ℝ} {z : ℕ → ℤ}

private theorem split_absorb (hρ : 1 ≤ ρ) (hl : 1 ≤ log (2*ρ))
    (hbase : √ρ * log (2*ρ)^4 ≤ ρ^(2/3:ℝ)) :
    √(2*ρ*log (2*ρ)) + 2*log (2*ρ) ≤ 4 * ρ^(2/3:ℝ) := by
  have hr := zero_le_one.trans hρ
  have hs := Real.one_le_sqrt.mpr hρ
  have ht := le_self_pow₀ hl (by decide : (4:ℕ) ≠ 0)
  have h₁ : √(2:ℝ) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h₂ : √(log (2*ρ)) ≤ log (2*ρ) := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  rw [sqrt_mul (by positivity : 0 ≤ 2*ρ),sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg ρ)) (h₂.trans ht)
    (sqrt_nonneg _) (by positivity)
  have h₄ := ht.trans (le_mul_of_one_le_left (by positivity) hs)
  linarith only [h₃,h₄,hbase]

noncomputable def initialConstant (A c B : ℝ) :=
  A * (192*(12*c + 32 + 72*B) + 384*c)

theorem initialConstant_nonneg {A : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) (hB : 0 ≤ B) :
    0 ≤ initialConstant A c B := by unfold initialConstant; positivity

private theorem initial_arithmetic {A X Y w H k R Q : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hB : 0 ≤ B) (hw : 0 ≤ w) (hH : 0 ≤ H) (hR : 0 ≤ R) (hY : 0 ≤ Y)
    (hk : k*w ≤ H) (hQ : Q ≤ R) (hX : X ≤ H*((6*c + 24*B)*R + Y)) :
    4 * (2 * (24 * A * w * (2 * X + (32 + 24 * B) * H * Q)) +
      k * (8 * (A*w) * (12 * (c*R) * w))) ≤
      w*H*(initialConstant A c B * (R+Y)) := by
  have h₁ := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ A*w)
  have h₂ := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ A*w*(32+24*B)*H)
  have h₃ := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ A*w*c*R)
  have h₄ : 0 ≤ A*w*H*Y := by positivity
  have h₅ : 0 ≤ A*w*H*Y*c := by positivity
  have h₆ : 0 ≤ A*w*H*Y*B := by positivity
  unfold initialConstant
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

private theorem initial_group_terms {D : ClockTree} {j : ℕ}
    (hρ : 1 ≤ ρ) (hl : 1 ≤ log (2*ρ))
    (hbase : √ρ * log (2*ρ)^4 ≤ ρ^(2/3:ℝ))
    (hc : 0 ≤ c) (hB : 0 ≤ B) (hd : m ≤ d)
    (e : ClockNode m → ℝ) (he : ∀ p, 0 ≤ e p) (hs : (∑ p, e p) ≤ 2 * splitBudget d ρ B) :
    let T := group D ρ m j
    let w := (width d m : ℝ)
    let H := (2:ℝ)^d
    let R := ρ^(2/3:ℝ)
    (∑ p ∈ T, (6*(c*R)*w + w/2 * splitImbalance D p + 3*e p)) ≤
      H*((6*c+24*B)*R + (2:ℝ)^j * groupFraction D ρ m j * R) := by
  intro T w H R
  let N := (2:ℝ)^m
  have hn : 0 < N := by unfold N; positivity
  have hw : 0 ≤ w := Nat.cast_nonneg _
  have hR : 0 ≤ R := rpow_nonneg (zero_le_one.trans hρ) _
  have hh : N*w = H := by unfold N w H; exact_mod_cast width_mul hd
  have hH : 0 ≤ H := by unfold H; positivity
  have hk : (T.card:ℝ) ≤ N := by unfold N; exact_mod_cast (card_le_univ T).trans_eq (card_clockNode m)
  have hk' := (mul_le_mul_of_nonneg_right hk hw).trans_eq hh
  have hfrac : H * groupFraction D ρ m j = T.card * w := by
    change H * (T.card / N) = _
    rw [← hh]
    field_simp
  have h₁ := (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun p _ _ => he p)).trans hs
  have h₂ : (∑ p ∈ T, e p) ≤ 8*B*H*R := by
    refine h₁.trans ?_
    unfold splitBudget
    have hh' := mul_le_mul_of_nonneg_left (split_absorb hρ hl hbase)
      (by positivity : 0 ≤ B*H)
    change B * H * _ ≤ B * H * (4*R) at hh'
    change 2 * (B * H * _) ≤ _
    linarith only [hh']
  have hu (p) (hp : p ∈ T) :
      6*(c*R)*w + w/2 * splitImbalance D p + 3*e p ≤
        6*(c*R)*w + w/2 * (2*(2:ℝ)^j * R) + 3*e p :=
    add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (group_imbalance (zero_lt_one.trans_le hρ) hp) (by positivity)) _) _
  refine (sum_le_sum hu).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have h₃ := mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ c*R)
  have h₄ := congrArg (fun t : ℝ => (2:ℝ)^j * t * R) hfrac
  linarith only [h₂,h₃,h₄]

theorem initial_frozen [IsProbabilityMeasure μ] (hY : MemLp Y 2 μ)
    (hμ : ∫ ω, Y ω ∂μ = 0) (hpos : ∀ x : ℝ, |x| ≤ 2 → 1 ≤ clock μ Y x)
    (hc : 1 ≤ c) (hC : ∀ x, clock μ Y x ≤ c/2)
    (hρ : 1 ≤ ρ) (hl : 1 ≤ log (2*ρ))
    (hbase : √ρ * log (2*ρ)^4 ≤ ρ^(2/3:ℝ)) (hB : 0 ≤ B)
    (h : VarianceInputs μ Y S n r d ρ B)
    (hm : ClockGrid.start (log n) ≤ m+1) (hd : m+1 < d)
    (hz : IsSchedule r (2^d) z) (j : ℕ) :
    let D := density (clock μ Y) S z n r d
    let T := group D ρ (m+1) j
    let a := weights ρ D T
    let F := initialConstant (1 + ∫ x, Y x ^ 2 ∂μ) c B
    frozenVariance μ Y n (fun t y => ∑ p ∈ T,
      a p * comparisonIncrement μ Y S z n r d (c*ρ^(2/3:ℝ)) p t y) ≤
      width d (m+1) * (2:ℝ)^d * initialVariance D ρ F (m+1) j := by
  intro D T a F
  have hK := clock_nonneg (hY.integrable (by norm_num)) hμ
  have hR := one_le_rpow hρ (by norm_num : (0:ℝ) ≤ 2/3)
  have hc' := le_mul_of_one_le_right (zero_le_one.trans hc) hR
  have hh := h m hm hd
  obtain ⟨e,hs,he⟩ := hh.2.2 z hz.1
  have hy : 0 ≤ ∫ x, Y x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hA := add_nonneg zero_le_one hy
  have ha : ∀ p ∈ T, |a p| ≤ 2 := weights_bound (zero_lt_one.trans_le hρ) (density_nonneg hK)
  refine (hh.1.weighted_adjacent hY hμ hpos ((zero_lt_one.trans_le hc).trans_le hc')
    (fun x => (hC x).trans (div_le_div_of_nonneg_right hc' (by norm_num))) hz.1 hd T e a
    (fun p _ => he p) ha).trans ?_
  have hk : (T.card:ℝ) * width d (m+1) ≤ (2:ℝ)^d := by
    exact_mod_cast (Nat.mul_le_mul_right (width d (m+1))
      ((card_le_univ T).trans_eq (card_clockNode _))).trans_eq (width_mul hd.le)
  exact initial_arithmetic hA (zero_le_one.trans hc) hB (Nat.cast_nonneg _)
    (by positivity : 0 ≤ (2:ℝ)^d) (zero_le_one.trans hR)
    (mul_nonneg (mul_nonneg (by positivity) (group_fraction_bounds D ρ (m+1) j).1)
      (zero_le_one.trans hR)) hk hbase
    (initial_group_terms (D := D) (j := j) hρ hl hbase (zero_le_one.trans hc)
      hB hd.le e (fun p => (he p).nonneg) hs)

end KiwiLean.P5a.SparseReplay

import KiwiLean.R411.NearLarge
import KiwiLean.R411.MiddleOrders
import KiwiLean.R411.SmallOrders

/-! # A common near-region comparison for §§6.1 and 6.2

For k ≥ 38 and r ≥ 50 the weaker cutoff in (5) suffices in both
ranges. Only t₀ < t₁ is used. In particular we need no lower bound
on the location of the first node relative to H.
-/

noncomputable section
namespace KiwiLean.R411.NearMiddle
open Real Middle NearLarge

variable {n k : ℕ}

def d (n k : ℕ) := 0.25 * ((k:ℝ)/n)^2
def β (n k : ℕ) := scale n (k+1) / scale n k
def t₀ (n k : ℕ) := scale n k * d n k
def near (n k : ℕ) (t₁ : ℝ) :=
  2 / (2*(k:ℝ)+1) * exp (-(β n k - 1/t₁) * t₀ n k) +
    (1+d n k)/(1-d n k) * exp (-β n k * t₀ n k) / (((n-k:ℕ):ℝ)*β n k)

private theorem beta_lower (hk : 38 ≤ k) (hr : 50 ≤ n-k) : 0.95 ≤ β n k := by
  have hk' : (38:ℝ) ≤ k := by exact_mod_cast hk
  have hr' : (k:ℝ)+50 ≤ n := by exact_mod_cast (show k+50 ≤ n by omega)
  have h : (0:ℝ) < (n:ℝ)^2-(k:ℝ)^2 := by nlinarith
  unfold β scale
  rw [le_div_iff₀ (by positivity), Nat.cast_add, Nat.cast_one, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
  have fac : 0.98 * ((n:ℝ)^2-(k:ℝ)^2) ≤ (n:ℝ)^2-((k:ℝ)+1)^2 := by
    nlinarith
  have lin : (0.95:ℝ)*(2*((k:ℝ)+1)+1) ≤ 0.98*(2*(k:ℝ)+1) := by linarith
  linarith [mul_le_mul_of_nonneg_right lin h.le,
    mul_le_mul_of_nonneg_right fac (by positivity : 0 ≤ 2*(k:ℝ)+1)]

private theorem time_lower (hk : 38 ≤ k) (hr : 50 ≤ n-k) :
    0.122 * H n k ≤ t₀ n k := by
  have hk' : (38:ℝ) ≤ k := by exact_mod_cast hk
  have hn : 0 < n := by omega
  have H0 : 0 ≤ H n k := le_trans (by positivity) (H_lower hn (by omega))
  have ht : t₀ n k = (0.25*(k:ℝ)/(2*(k:ℝ)+1)) * H n k := by
    unfold t₀ scale d H
    field_simp
  rw [ht]
  apply mul_le_mul_of_nonneg_right _ H0
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem upper (hk : 38 ≤ k) (hr : 50 ≤ n-k) {t : ℝ} (ht : t₀ n k < t) :
    near n k t ≤ 5 / ((min k (n-k):ℕ):ℝ) * exp (-0.115 * H n k) := by
  let j : ℝ := ((min k (n-k):ℕ):ℝ)
  have jp : 0 < j := by dsimp [j]; exact_mod_cast (show 0 < min k (n-k) by omega)
  have jk : j ≤ k := by dsimp [j]; exact_mod_cast min_le_left k (n-k)
  have jr : j ≤ ((n-k:ℕ):ℝ) := by dsimp [j]; exact_mod_cast min_le_right k (n-k)
  have H0 : 0 ≤ H n k := le_trans (by positivity) (H_lower (by omega) (by omega))
  have bp := beta_lower hk hr
  have tp := time_lower hk hr
  have tpos : 0 < t := by linarith
  have rate : -β n k*t₀ n k ≤ -0.115 * H n k := by
    linarith [mul_le_mul bp tp (by positivity) (by linarith)]
  have one : -(β n k - 1/t)*t₀ n k ≤ 1 + -0.115 * H n k := by
    have e := (div_lt_one tpos).mpr ht
    rw [div_eq_mul_inv] at e
    rw [one_div]
    linarith
  have h₁ : exp (-(β n k - 1/t)*t₀ n k) ≤ 3 * exp (-0.115 * H n k) := by
    apply (exp_le_exp.mpr one).trans
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos _).le
  have h₂ : (1+d n k) / (1-d n k) / (((n-k:ℕ):ℝ)*β n k) ≤ 2/j := by
    have hd : d n k ≤ 0.25 := by
      have rat : (k:ℝ)/n ≤ 1 := (div_le_one (by exact_mod_cast (show 0 < n by omega))).mpr
        (by exact_mod_cast (show k ≤ n by omega))
      unfold d
      nlinarith [show 0 ≤ (k:ℝ)/n by positivity]
    have rp : 0 < ((n-k:ℕ):ℝ) := jp.trans_le jr
    have hp : 0 < β n k := by linarith
    have rat : (1+d n k)/(1-d n k) ≤ 1.8 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    rw [div_le_div_iff₀ (by positivity) jp]
    linarith [mul_le_mul_of_nonneg_right rat jp.le, mul_le_mul_of_nonneg_left bp rp.le]
  have h₃ : 2 / (2*(k:ℝ)+1) ≤ 1/j := by
    rw [div_le_div_iff₀ (by positivity) jp]
    linarith
  unfold near
  rw [mul_div_right_comm ((1+d n k)/(1-d n k))]
  refine (add_le_add (mul_le_mul h₃ h₁ (by positivity) (by positivity))
    (mul_le_mul h₂ (exp_le_exp.mpr rate) (by positivity) (by positivity))).trans ?_
  change _ ≤ 5 / j * _
  exact le_of_eq (by ring)


theorem middle (hk : 50 ≤ k) (hr : 50 ≤ n-k) {t : ℝ} (ht : t₀ n k < t) :
    near n k t < 0.22 / √((min k (n-k):ℕ):ℝ) * exp (-0.073*H n k) := by
  let j : ℝ := ((min k (n-k):ℕ):ℝ)
  have hj : 50 ≤ j := by dsimp [j]; exact_mod_cast (show 50 ≤ min k (n-k) by omega)
  have hH : 37.5 ≤ H n k := by
    have := H_lower (n := n) (k := k) (by omega) (by omega)
    dsimp [j] at hj
    linarith
  have hs : 7 ≤ √j := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have he : 3.5 ≤ exp (0.042 * H n k) := by
    refine le_trans (b := exp 1.575) ?_ (exp_le_exp.mpr (by linarith))
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.575) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  refine lt_of_le_of_lt (upper (by omega) hr ht) ?_
  change 5 / j * _ < 0.22 / √j * _
  rw [show -0.073 * H n k = 0.042 * H n k + -0.115 * H n k by ring,exp_add,← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (exp_pos _)
  have hsp : 0 < √j := by linarith
  have hjp : 0 < j := by linarith
  rw [div_mul_eq_mul_div, div_lt_div_iff₀ hjp hsp, ← sq_sqrt hjp.le, sqrt_sq hsp.le]
  have cost : 5 < 0.22 * exp (0.042 * H n k) * √j := by
    linarith [mul_le_mul he hs (by norm_num) (exp_pos _).le]
  rw [sq, ← mul_assoc]
  exact mul_lt_mul_of_pos_right cost hsp

theorem small (hk : 38 ≤ k) (hr : k ≤ n-k) {t : ℝ} (ht : t₀ n k < t)
    (hr' : 50 ≤ n-k) :
    near n k t < 0.543 * exp (-0.077*k) := by
  refine lt_of_le_of_lt (upper hk hr' ht) ?_
  have hH := H_lower (n := n) (k := k) (by omega) (by omega)
  rw [min_eq_left hr] at hH ⊢
  have hk' : (38:ℝ) ≤ k := by exact_mod_cast hk
  apply mul_lt_mul_of_lt_of_le_of_nonneg_of_pos _ _ (by positivity) (by positivity)
  · rw [div_lt_iff₀ (by linarith)]
    linarith
  · exact exp_le_exp.mpr (by linarith)

/-- One actual admissible witness, uniform over the possible first nodes. -/
theorem all_nodes (hk : 38 ≤ k) (hr : 50 ≤ n-k) (hn : 50 ≤ k ∨ 256 ≤ n) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ ∀ t : ℝ, t₀ n k < t →
      near n k t < |iteratedDeriv k f 0| /
        iteratedDeriv k (fun x => (Polynomial.Chebyshev.T ℝ n).eval x) 1 := by
  by_cases h : 50 ≤ k
  · obtain ⟨f,hf,lo⟩ := middle_orders_strong h hr
    exact ⟨f,hf,fun _ ht => (middle h hr ht).trans_le lo⟩
  obtain ⟨f,hf,lo⟩ := small_orders_exponential (n := n) (k := k) (by omega) (by omega) (by omega)
  exact ⟨f,hf,fun _ ht => (small hk (by omega) ht hr).trans lo⟩

#print axioms upper
#print axioms all_nodes
end KiwiLean.R411.NearMiddle

import KiwiLean.R411.LargeOrders

/-! # The large derivative orders before the first node

Compare the first entry of (9) plus the second entry of (10) directly
with the rational endpoint test. Multiplying β by B first eliminates
the need to round β. The inequality (1+d)(1-d) ≤ 1 absorbs one factor
in the second entry.
-/

namespace KiwiLean.R411.NearLarge
open Real

variable {k r : ℕ} {d B β t : ℝ}

private theorem first (hk : 207 ≤ k) (hr : 4 ≤ r) (hd : 0.2 ≤ d) (hp : 0 < B)
    (hβ : (r:ℝ)-1 ≤ β*B) (ht : B*d < t) :
    2 / (2*(k:ℝ)+1) * exp (-(β-1/t)*(B*d)) ≤ 0.02 * 0.854^r := by
  have ht' : 0 < t := lt_trans (mul_pos hp (by linarith)) ht
  have he : -(β-1/t)*(B*d) ≤ 1 + ((r-1:ℕ):ℝ)*(-0.2) := by
    have H := (div_lt_one ht').mpr ht
    have hs := mul_le_mul hβ hd (by norm_num) (by linarith [show (4:ℝ) ≤ r by exact_mod_cast hr] : 0 ≤ β*B)
    rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
    rw [div_eq_mul_inv] at H
    rw [one_div]
    linarith
  have small : exp (-0.2) ≤ 0.854 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
    linarith [Real.add_one_le_exp (0.2:ℝ)]
  have scale : 2 / (2*(k:ℝ)+1) ≤ 1/207 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (207:ℝ) ≤ k by exact_mod_cast hk]
  refine (mul_le_mul scale (exp_le_exp.mpr he) (exp_pos _).le (by norm_num)).trans ?_
  rw [exp_add,exp_nat_mul]
  have hw : (0.854:ℝ)^r = 0.854^(r-1)*0.854 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
  rw [hw]
  refine le_trans (b := 1/207*(3*(0.854:ℝ)^(r-1))) ?_ ?_
  · gcongr
    exact exp_one_lt_three.le
  · linarith [show 0 ≤ (0.854:ℝ)^(r-1) by positivity]

private theorem residual (hr : 4 ≤ r) (hd : 0.2 ≤ d) (hu : d ≤ 1)
    (four : r = 4 → 0.3 ≤ d) :
    1.13 / ((r:ℝ)-1) * (1-d)^(r-2) < 0.37 * 0.854^r := by
  rcases hr.eq_or_lt with h|h
  · subst r
    refine lt_of_le_of_lt (b := (1.13:ℝ)/((4:ℝ)-1)*0.7^2) ?_ (by norm_num)
    norm_num only [Nat.cast_ofNat,Nat.reduceSub]
    nlinarith [mul_nonneg (sub_nonneg.mpr (four rfl)) (show 0 ≤ 1.7-d by linarith)]
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 5 ≤ r by omega)
  subst r
  have hs : (1.13:ℝ)/((↑(5+m:ℕ):ℝ)-1) ≤ 1.13/4 := by
    push_cast
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [show 5+m-2 = 3+m by omega,pow_add,pow_add]
  refine lt_of_le_of_lt (b := 1.13/4*(0.8^3*(0.854:ℝ)^m)) ?_ ?_
  · gcongr <;> linarith
  · rw [← mul_assoc,← mul_assoc]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)


private theorem second (hr : 4 ≤ r) (hd : 0.2 ≤ d) (hu : d ≤ 1)
    (four : r = 4 → 0.3 ≤ d) (hb : B ≤ 1.13 * r) :
    B * (1+d) * (1-d)^(r-1) / ((r:ℝ)*(r-1:ℝ)) < 0.37 * 0.854^r := by
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0:ℝ) < r := by linarith
  have hs : (0:ℝ) < r - 1 := by linarith
  refine lt_of_le_of_lt ?_ (residual hr hd hu four)
  rw [show r-1 = r-2+1 by omega, pow_succ]
  calc
    _ ≤ 1.13 * r * (1+d) * ((1-d)^(r-2)*(1-d)) / ((r:ℝ)*(r-1:ℝ)) := by
      have hh : 0 ≤ 1-d := by linarith
      have hh' : 0 ≤ 1+d := by linarith
      gcongr
    _ = 1.13 / ((r:ℝ)-1) * (1-d)^(r-2) * ((1+d)*(1-d)) := by field_simp
    _ ≤ 1.13 / ((r:ℝ)-1) * (1-d)^(r-2) := by
      have hh : 0 ≤ 1-d := by linarith
      exact mul_le_of_le_one_right (by positivity) (by nlinarith [sq_nonneg d])

noncomputable def scale (n k : ℕ) : ℝ := ((n:ℝ)^2-(k:ℝ)^2)/(2*(k:ℝ)+1)
noncomputable def cutoff (n k : ℕ) : ℝ := 0.31*((k:ℝ)/n)^2

variable {n : ℕ}

private theorem parameters (hn : 256 ≤ n) (hl : 4 ≤ n-k) (hu : n-k ≤ 49) :
    0 < scale n k ∧ scale n k ≤ 1.13 * ((n-k:ℕ):ℝ) ∧
    ((n-k:ℕ):ℝ)-1 ≤ scale n (k+1) / scale n k * scale n k ∧
    0.2 ≤ cutoff n k ∧ cutoff n k ≤ 1 ∧ (n-k = 4 → 0.3 ≤ cutoff n k) := by
  have hn' : (256:ℝ) ≤ n := by exact_mod_cast hn
  have hk : (207:ℝ) ≤ k := by exact_mod_cast (show 207 ≤ k by omega)
  have hlo : (k:ℝ)+4 ≤ n := by exact_mod_cast (show k+4 ≤ n by omega)
  have hhi : (n:ℝ) ≤ k+49 := by exact_mod_cast (show n ≤ k+49 by omega)
  have hp : (0:ℝ) < n := by linarith
  have sp : 0 < scale n k := by
    unfold scale
    exact div_pos (by nlinarith) (by positivity)
  have ratio : (0.806:ℝ) ≤ k / (n:ℝ) := by rw [le_div_iff₀ hp]; linarith
  have top : (k:ℝ) / n ≤ 1 := (div_le_one hp).mpr (by linarith)
  refine ⟨sp,?_,?_,?_,?_,?_⟩
  · rw [scale, Nat.cast_sub (by omega : k ≤ n),div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ n-k by linarith)
      (show (0:ℝ) ≤ 1.13*(2*(k:ℝ)+1)-(n+k:ℝ) by linarith)]
  · rw [div_mul_cancel₀ _ sp.ne',scale,Nat.cast_sub (by omega : k ≤ n), Nat.cast_add, Nat.cast_one,
      le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((n:ℝ)-k-2)]
  · unfold cutoff
    nlinarith
  · unfold cutoff
    nlinarith
  · intro eq
    have e : (n:ℝ) = k+4 := by exact_mod_cast (show n=k+4 by omega)
    have h : (0.984:ℝ) ≤ k / (n:ℝ) := by rw [le_div_iff₀ hp]; linarith
    unfold cutoff
    nlinarith

noncomputable def nodalTerm (n k : ℕ) (t₁ : ℝ) : ℝ :=
  2 / (2*(k:ℝ)+1) * exp (-(scale n (k+1)/scale n k - 1/t₁) * (scale n k * cutoff n k))

noncomputable def residualTerm (n k : ℕ) : ℝ :=
  scale n k * (1+cutoff n k) * (1-cutoff n k)^(n-k-1) /
    (((n-k:ℕ):ℝ)*(((n-k:ℕ):ℝ)-1))

/-- The first entry in (9) plus the second in (10), throughout §6.3. -/
theorem sum_lt_test (hn : 256 ≤ n) (hl : 4 ≤ n-k) (hu : n-k ≤ 49)
    (ht : scale n k * cutoff n k < t) :
    nodalTerm n k t + residualTerm n k < 0.4 * 0.854^(n-k) := by
  obtain ⟨sp,hb,hβ,hd,hd',four⟩ := parameters hn hl hu
  have h := add_lt_add_of_le_of_lt (first (k := k) (by omega) hl hd sp hβ ht)
    (second hl hd hd' four hb)
  refine lt_trans h ?_
  rw [← add_mul]
  exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

/-- A single test dominates the near bound for every possible first node. -/
theorem all_nodes (hn : 256 ≤ n) (hl : 4 ≤ n-k) (hu : n-k ≤ 49) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ ∀ t₁ : ℝ, scale n k * cutoff n k < t₁ →
      nodalTerm n k t₁ + residualTerm n k <
        |iteratedDeriv k f 0| /
          iteratedDeriv k (fun x => (Polynomial.Chebyshev.T ℝ n).eval x) 1 := by
  obtain ⟨f,hf,lower⟩ := large_orders_rational hn hl hu
  exact ⟨f,hf,fun _ ht => (sum_lt_test hn hl hu ht).trans_le lower⟩

#print axioms sum_lt_test
#print axioms all_nodes
end KiwiLean.R411.NearLarge

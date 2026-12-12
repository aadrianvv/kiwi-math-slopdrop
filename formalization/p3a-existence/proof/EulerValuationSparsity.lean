import ExactEulerSparsity
namespace KiwiLean.P3a
open ArithmeticFunction
open scoped BigOperators

theorem valuationProduct_upper (S : Finset ℕ) (v : S→ℕ)
    (P T : ℕ) (hP : 1≤P) (hp : ∀ p : S,p.val≤P) (hT : ∑ p,v p≤T) :
    valuationProduct S v≤P^T := by
  calc
    _ ≤ ∏ p : S, P^v p := Finset.prod_le_prod (fun p _ => Nat.pow_le_pow_left (hp p) _)
    _ = P^(∑ p,v p) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hT

theorem valuation_card_square_growth (e : ArithmeticFunction ℤ) (S : Finset ℕ)
    (hS : ∀ p∈S,p.Prime) (B C : ℝ) (hB : 0≤B) (hC : 0≤C)
    (h : ∀ X : ℕ, (((Finset.Icc 1 X).filter fun n => e n≠0).card:ℝ) ≤
      (B+C*Real.log ((X:ℝ)+1))^2) :
    ∃ K : ℝ, 0≤K ∧ ∀ (T : ℕ) (F : Finset (S→ℕ)),
      (∀ v∈F, (∑ p,v p)≤T ∧ e (valuationProduct S v)≠0) →
      (F.card:ℝ) ≤ K^2*((T:ℝ)+1)^2 := by
  classical
  let P := 2+∑ p : S,p.val
  have hP : 1≤P := by dsimp [P]; omega
  have hPR : (1:ℝ)≤P := by exact_mod_cast hP
  have hPp (p : S) : p.val≤P := by
    exact (Finset.single_le_sum (f:=fun p : S => p.val)
      (fun p _ => Nat.zero_le _) (Finset.mem_univ p)).trans (Nat.le_add_left _ _)
  let K := B+C*Real.log 2+C*Real.log P
  have hlog2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogP : 0≤Real.log P := Real.log_nonneg hPR
  have hK : 0≤K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro T F hF
  let D := (Finset.Icc 1 (P^T)).filter fun n => e n≠0
  have hs : F.image (valuationProduct S) ⊆ D := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hvT,he⟩ := hF v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨valuationProduct_pos S hS v,valuationProduct_upper S v P T hP hPp hvT⟩,he⟩
  have hinj : Function.Injective (valuationProduct S) := by
    intro v u he
    have H := congrArg (valuationVector S) he
    simpa only [valuationProduct_vector_self S hS] using H
  have hc : F.card≤D.card := by
    rw [←Finset.card_image_of_injective F hinj]
    exact Finset.card_le_card hs
  have hcap : (F.card:ℝ) ≤ (B+C*Real.log (((P^T:ℕ):ℝ)+1))^2 :=
    (by exact_mod_cast hc : (F.card:ℝ)≤D.card).trans (h (P^T))
  have hp0 : 0<(P:ℝ)^T := pow_pos (zero_lt_one.trans_le hPR) _
  have hp1 : 1≤(P:ℝ)^T := one_le_pow₀ hPR
  obtain H := Real.log_le_log (show 0<(P:ℝ)^T+1 by positivity)
    (show (P:ℝ)^T+1≤2*(P:ℝ)^T by linarith)
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hp0.ne',Real.log_pow] at H
  have hL : B+C*Real.log (((P^T:ℕ):ℝ)+1) ≤ K*((T:ℝ)+1) := by
    rw [Nat.cast_pow]
    have H' := mul_le_mul_of_nonneg_left H hC
    have HT : 0≤(T:ℝ) := by positivity
    have H'' := mul_nonneg (show 0≤B+C*Real.log 2 by positivity) HT
    dsimp [K]
    nlinarith
  have hL0 : 0≤B+C*Real.log (((P^T:ℕ):ℝ)+1) := by
    have H' := Real.log_nonneg (show 1≤(((P^T:ℕ):ℝ)+1) by linarith [Nat.cast_nonneg (α:=ℝ) (P^T)])
    positivity
  exact hcap.trans ((pow_le_pow_left₀ hL0 hL _).trans_eq (mul_pow _ _ _))

#print axioms valuation_card_square_growth
end KiwiLean.P3a

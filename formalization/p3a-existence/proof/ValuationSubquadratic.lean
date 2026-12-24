import DiscLogSmoothLittleO
import EulerLogSmoothInversion
import ExactEulerSparsity

namespace KiwiLean.P3a
open ArithmeticFunction
open scoped BigOperators

theorem smooth_euler_subquadratic_support (e : ArithmeticFunction ℤ) (S : Finset ℕ)
    (hS : ∀ p∈S,p.Prime)
    (h : ∀ ε : ℝ, 0<ε → ∃ X₀ : ℕ, ∀ X≥X₀,
      (∑ n∈(Finset.Icc 1 X).filter (fun n => n.primeFactors⊆S),
        ‖-(complexArithmetic e*reciprocalIndex) n‖^2) ≤ ε*(Real.log ((X:ℝ)+1))^2) :
    ∀ ε : ℝ, 0<ε → ∃ X₀ : ℕ, ∀ X≥X₀,
      (((Finset.Icc 1 X).filter fun n => n.primeFactors⊆S ∧ e n≠0).card:ℝ)
        ≤ ε*(Real.log ((X:ℝ)+1))^2 := by
  classical
  intro ε hε
  let c : ℝ := ((∏ p∈S,p).divisors.card:ℕ)
  have hc : 0<c := by
    dsimp [c]
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr
      (show (∏ p∈S,p)≠0 from Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).ne_zero))⟩
  obtain ⟨X₀,hX₀⟩ := h (ε/c^2) (by positivity)
  refine ⟨X₀,?_⟩
  intro X hX
  have H := smooth_euler_log_square_le S hS e (fun n => -(complexArithmetic e*reciprocalIndex) n) (fun _ => rfl) X
  have Hc := finite_integral_support_le_square_sum e ((Finset.Icc 1 X).filter (fun n => n.primeFactors⊆S))
  rw [Finset.filter_filter] at Hc
  refine (Hc.trans H).trans ?_
  have HH := mul_le_mul_of_nonneg_left (hX₀ X hX) (sq_nonneg c)
  refine HH.trans_eq ?_
  field_simp [hc.ne']

theorem valuation_euler_support_subquadratic (e : ArithmeticFunction ℤ) (S : Finset ℕ)
    (hS : ∀ p∈S,p.Prime)
    (h : ∀ ε : ℝ, 0<ε → ∃ X₀ : ℕ, ∀ X≥X₀,
      (((Finset.Icc 1 X).filter fun n => n.primeFactors⊆S ∧ e n≠0).card:ℝ)
        ≤ ε*(Real.log ((X:ℝ)+1))^2) :
    ∀ ε : ℝ, 0<ε → ∃ T₀ : ℕ, ∀ T≥T₀, ∀ F : Finset (S→ℕ),
      (∀ v∈F, (∑ p,v p)≤T ∧ e (valuationProduct S v)≠0) →
      (F.card:ℝ)≤ε*((T:ℝ)+1)^2 := by
  classical
  intro ε hε
  let P := 2+∑ p : S,p.val
  have hP : 2≤P := by dsimp [P]; omega
  have hPp (p : S) : p.val≤P :=
    (Finset.single_le_sum (f:=fun p : S => p.val)
      (fun p _ => Nat.zero_le _) (Finset.mem_univ p)).trans (Nat.le_add_left _ _)
  let A := Real.log 2+Real.log P
  have hP' : (1:ℝ)≤P := by exact_mod_cast (show 1≤P by omega)
  have hA : 0<A := add_pos_of_pos_of_nonneg (Real.log_pos (by norm_num)) (Real.log_nonneg hP')
  obtain ⟨T₀,hT₀⟩ := h (ε/A^2) (by positivity)
  have hpow (T : ℕ) : T+1≤P^T := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [pow_succ]
      have HH := Nat.mul_le_mul ih hP
      omega
  refine ⟨T₀,?_⟩
  intro T hT F hF
  let I := (Finset.Icc 1 (P^T)).filter (fun n => n.primeFactors⊆S ∧ e n≠0)
  have hI : F.image (valuationProduct S) ⊆ I := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hV,hEv⟩ := hF v hv
    have Hs : (valuationProduct S v).primeFactors⊆S := valuationProduct_primeFactors S hS v
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨valuationProduct_pos S hS v,valuationProduct_upper S v P T (by omega) hPp hV⟩,Hs,hEv⟩
  have hinj : Function.Injective (valuationProduct S) := by
    intro v u he
    simpa only [valuationProduct_vector_self S hS] using (congrArg (valuationVector S) he)
  have hcard : F.card≤I.card := by
    rw [←Finset.card_image_of_injective F hinj]
    exact Finset.card_le_card hI
  refine (by exact_mod_cast hcard : (F.card:ℝ)≤I.card).trans ?_
  have hbound := hT₀ (P^T) (hT.trans ((Nat.le_succ T).trans (hpow T)))
  have hp0 : 0<(P:ℝ)^T := pow_pos (zero_lt_one.trans_le hP') _
  have hp1 : 1≤(P:ℝ)^T := one_le_pow₀ hP'
  have H := Real.log_le_log (show 0<(P:ℝ)^T+1 by positivity)
    (show (P:ℝ)^T+1≤2*(P:ℝ)^T by linarith)
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hp0.ne',Real.log_pow] at H
  have HH : Real.log (((P^T:ℕ):ℝ)+1)≤A*((T:ℝ)+1) := by
    rw [Nat.cast_pow]
    dsimp [A]
    have H₁ : 0≤(T:ℝ)*Real.log 2 := by positivity
    have H₂ := Real.log_nonneg hP'
    nlinarith only [H,H₁,H₂]
  have H₀ : 0≤Real.log (((P^T:ℕ):ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (P^T)])
  have HG := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ H₀ HH 2) (show 0≤ε/A^2 by positivity)
  refine hbound.trans (HG.trans_eq ?_)
  rw [mul_pow]
  field_simp [hA.ne']

#print axioms valuation_euler_support_subquadratic
end KiwiLean.P3a

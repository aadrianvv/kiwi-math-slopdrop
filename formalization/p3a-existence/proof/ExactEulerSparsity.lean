import EulerLogSupportBound
namespace KiwiLean.P3a
open ArithmeticFunction
open scoped BigOperators

theorem finite_integral_support_le_square_sum (e : ArithmeticFunction ℤ) (T : Finset ℕ) :
    ((T.filter fun n => e n≠0).card:ℝ) ≤ ∑ n∈T, ‖(e n:ℂ)‖^2 := by
  classical
  calc
    _ = ∑ n∈T.filter (fun n => e n≠0), (1:ℝ) := by simp
    _ ≤ ∑ n∈T.filter (fun n => e n≠0), ‖(e n:ℂ)‖^2 := by
      apply Finset.sum_le_sum
      intro n hn
      have h := (Finset.mem_filter.mp hn).2
      have h' : (1:ℝ)≤‖(e n:ℂ)‖ := by
        rw [Complex.norm_intCast]
        have H : (0:ℤ) < |e n| := abs_pos.mpr h
        exact_mod_cast (show (1:ℤ) ≤ |e n| from by omega)
      nlinarith
    _ ≤ ∑ n∈T, ‖(e n:ℂ)‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)

set_option maxHeartbeats 1500000 in
/-- Arbitrary positive weighted counts enforce a logarithmic-square bound
on the number of nonzero Euler coefficients up to n. -/
theorem normalized_counts_Euler_sparsity {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι→ℕ) (hw : ∀ i,0<w i) (A : Set ℕ) (hA : 0∈A)
    (N C : ℕ) (hc : 0<C) (hcount : ∀ n≥N,repCount w A n=C) :
    ∃ (B : PowerSeries ℤ) (hB : PowerSeries.constantCoeff B=1) (U : Polynomial ℤ)
      (S : Finset ℕ) (K₁ K₂ : ℝ),
      U.coeff 0=1 ∧ characteristicSeries A = (U : PowerSeries ℤ)*B ∧
      (∀ p∈S,p.Prime) ∧ (∀ i,(w i).primeFactors⊆S) ∧ 0≤K₁ ∧ 0≤K₂ ∧
      (∀ n, ¬n.primeFactors⊆S → integralEulerExponent (formalUnitOfSeries B hB) n=0) ∧
      ∀ X : ℕ, (((Finset.Icc 1 X).filter fun n =>
        integralEulerExponent (formalUnitOfSeries B hB) n≠0).card:ℝ) ≤
          (K₁+K₂*Real.log ((X:ℝ)+1))^2 := by
  classical
  obtain ⟨U,R,H,B,hB,E,hE,S,_,hU0,hR0,_,hH0,hQB,hH,hEr,_,_,hS,hW,_,he,heS,_,_⟩ :=
    normalized_counts_bounded_euler w hw A hA N C hc hcount
  let e := integralEulerExponent (formalUnitOfSeries B hB)
  obtain ⟨L,_,hL,hLb⟩ := disc_log_has_euler_coefficients w hw R E hE hEr e he H hH0
    (fun z hz => ⟨(hH z hz).1,(hH z hz).2.1⟩) (fun z hz => (hH z hz).2.2.2)
  obtain ⟨r,K,D,_,hr,hK,hD,hbound⟩ := reduced_quotient_log_envelope w hw A U R H hU0 hR0
    (fun z hz => (hH z hz).2.1) (fun z hz => (hH z hz).2.2.1) (fun z hz => (hH z hz).2.2.2)
  obtain ⟨K',D',hK',hD',hLog⟩ := discSeries_logarithmic_square_bound hLb r K D hr hK hD
    (fun z hz hz1 => by rw [(hL z hz1).2.2]; exact hbound z hz hz1)
  let c : ℝ := ((∏ p∈S,p).divisors.card:ℕ)
  let b (m : ℕ) := -(complexArithmetic e*reciprocalIndex) m
  refine ⟨B,hB,U,S,4*c*K',4*c*D',hU0,hQB,hS,hW,by positivity,by positivity,heS,?_⟩
  intro X
  change (((Finset.Icc 1 X).filter fun n => e n≠0).card:ℝ) ≤ _
  calc
    _ ≤ ∑ n∈Finset.Icc 1 X, ‖(e n:ℂ)‖^2 := finite_integral_support_le_square_sum e _
    _ ≤ c^2*∑ n∈Finset.Icc 1 X, ‖b n‖^2 := euler_log_square_le S hS e heS b (fun _ => rfl) X
    _ ≤ c^2*(16*(K'+D'*Real.log ((X:ℝ)+1))^2) :=
      mul_le_mul_of_nonneg_left (hLog X) (sq_nonneg c)
    _ = _ := by ring

#print axioms normalized_counts_Euler_sparsity
end KiwiLean.P3a

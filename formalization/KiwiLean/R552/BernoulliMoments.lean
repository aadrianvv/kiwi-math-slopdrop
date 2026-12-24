import KiwiLean.R552.TiltedBernoulli

/-! # Exact first three moments of the finite Bernoulli generating product

No probabilistic independence axiom is needed: multiplication by
a linear factor adds one Bernoulli trial, as is visible coefficient
by coefficient. These are the moments needed for the block variance.
-/

set_option autoImplicit false

open Set Finset Polynomial
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

def bernoulliPGF (s : Multiset ℝ) : ℝ[X] :=
  (s.map (fun p => Polynomial.C (1-p) + Polynomial.C p*X)).prod

def finiteMoment (P : ℝ[X]) (n k : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (n+1), P.coeff t*(t:ℝ)^k

def bernoulliMean (s : Multiset ℝ) : ℝ := s.sum

def bernoulliVariance (s : Multiset ℝ) : ℝ :=
  (s.map (fun p => p*(1-p))).sum

def bernoulliThird (s : Multiset ℝ) : ℝ :=
  (s.map (fun p => p*(1-p)*(1-2*p))).sum

theorem bernoulliPGF_degree_le (s : Multiset ℝ) : (bernoulliPGF s).natDegree ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [bernoulliPGF]
  | cons a t ih =>
    simp only [bernoulliPGF,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons] at *
    have H : (Polynomial.C (1-a)+Polynomial.C a*X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    exact natDegree_mul_le.trans (by omega)

private theorem bernoulli_step (P : ℝ[X]) {n : ℕ} (hP : P.natDegree ≤ n)
    (a : ℝ) (ψ : ℕ → ℝ) :
    (∑ t ∈ Finset.range (n+2), ((Polynomial.C (1-a)+Polynomial.C a*X)*P).coeff t*ψ t) =
      (1-a)*(∑ t ∈ Finset.range (n+1), P.coeff t*ψ t) +
        a*(∑ t ∈ Finset.range (n+1), P.coeff t*ψ (t+1)) := by
  have H (t : ℕ) : ((Polynomial.C (1-a)+Polynomial.C a*X)*P).coeff t =
      (1-a)*P.coeff t+a*(X*P).coeff t := by
    rw [add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul]
  simp_rw [H,add_mul,Finset.sum_add_distrib,mul_assoc]
  rw [← Finset.mul_sum,← Finset.mul_sum]
  have hL : (∑ t ∈ Finset.range (n+2), P.coeff t*ψ t) =
      ∑ t ∈ Finset.range (n+1), P.coeff t*ψ t := by
    rw [Finset.sum_range_succ,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n+1),
      zero_mul,add_zero]
  have hR : (∑ t ∈ Finset.range (n+2), (X*P).coeff t*ψ t) =
      ∑ t ∈ Finset.range (n+1), P.coeff t*ψ (t+1) := by
    rw [Finset.sum_range_succ',coeff_X_mul_zero,zero_mul,add_zero]
    exact Finset.sum_congr rfl fun t _ => by rw [coeff_X_mul]
  rw [hL,hR]

private theorem shifted_moment_one (P : ℝ[X]) (n : ℕ) :
    (∑ t ∈ Finset.range (n+1), P.coeff t*((t+1:ℕ):ℝ)^1) =
      finiteMoment P n 1 + finiteMoment P n 0 := by
  simp only [finiteMoment,← Finset.sum_add_distrib,Nat.cast_succ,pow_one,pow_zero]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem shifted_moment_two (P : ℝ[X]) (n : ℕ) :
    (∑ t ∈ Finset.range (n+1), P.coeff t*((t+1:ℕ):ℝ)^2) =
      finiteMoment P n 2 + 2*finiteMoment P n 1 + finiteMoment P n 0 := by
  simp only [finiteMoment,Finset.mul_sum,← Finset.sum_add_distrib,Nat.cast_succ,pow_one,pow_zero]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem shifted_moment_three (P : ℝ[X]) (n : ℕ) :
    (∑ t ∈ Finset.range (n+1), P.coeff t*((t+1:ℕ):ℝ)^3) =
      finiteMoment P n 3 + 3*finiteMoment P n 2 + 3*finiteMoment P n 1 + finiteMoment P n 0 := by
  simp only [finiteMoment,Finset.mul_sum,← Finset.sum_add_distrib,Nat.cast_succ,pow_one,pow_zero]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem bernoulliPGF_moments (s : Multiset ℝ) :
    finiteMoment (bernoulliPGF s) s.card 0 = 1 ∧
      finiteMoment (bernoulliPGF s) s.card 1 = bernoulliMean s ∧
      finiteMoment (bernoulliPGF s) s.card 2 = bernoulliMean s^2+bernoulliVariance s ∧
      finiteMoment (bernoulliPGF s) s.card 3 =
        bernoulliMean s^3+3*bernoulliMean s*bernoulliVariance s+bernoulliThird s := by
  induction s using Multiset.induction_on with
  | empty =>
    norm_num [finiteMoment,bernoulliPGF,bernoulliMean,bernoulliVariance,bernoulliThird]
  | cons a s ih =>
    let P := bernoulliPGF s
    let n := s.card
    have H (k : ℕ) : finiteMoment (bernoulliPGF (a ::ₘ s)) (a ::ₘ s).card k =
        (1-a)*finiteMoment P n k +
          a*(∑ t ∈ Finset.range (n+1), P.coeff t*((t+1:ℕ):ℝ)^k) := by
      unfold finiteMoment
      rw [show bernoulliPGF (a ::ₘ s) = (Polynomial.C (1-a)+Polynomial.C a*X)*P by
        simp only [bernoulliPGF,P,Multiset.map_cons,Multiset.prod_cons]]
      simpa only [Multiset.card_cons,n] using
        bernoulli_step P (bernoulliPGF_degree_le s) a (fun t => (t:ℝ)^k)
    obtain ⟨h0,h1,h2,h3⟩ := ih
    change finiteMoment P n 0 = 1 at h0
    change finiteMoment P n 1 = _ at h1
    change finiteMoment P n 2 = _ at h2
    change finiteMoment P n 3 = _ at h3
    have hM : bernoulliMean (a ::ₘ s) = a+bernoulliMean s := by simp only [bernoulliMean,Multiset.sum_cons]
    have hV : bernoulliVariance (a ::ₘ s) = a*(1-a)+bernoulliVariance s := by
      simp only [bernoulliVariance,Multiset.map_cons,Multiset.sum_cons]
    have hT : bernoulliThird (a ::ₘ s) = a*(1-a)*(1-2*a)+bernoulliThird s := by
      simp only [bernoulliThird,Multiset.map_cons,Multiset.sum_cons]
    refine ⟨?_,?_,?_,?_⟩
    · rw [H]
      simp only [pow_zero]
      rw [show (∑ t ∈ Finset.range (n+1), P.coeff t*1) = finiteMoment P n 0 by
        simp only [finiteMoment,pow_zero]]
      rw [h0]
      ring
    · rw [H,shifted_moment_one,h0,h1,hM]
      ring
    · rw [H,shifted_moment_two,h0,h1,h2,hM,hV]
      ring
    · rw [H,shifted_moment_three,h0,h1,h2,h3,hM,hV,hT]
      ring

theorem bernoulliThird_le_variance {s : Multiset ℝ}
    (hs : ∀ p ∈ s, 0 ≤ p ∧ p ≤ 1) :
    bernoulliThird s ≤ bernoulliVariance s := by
  induction s using Multiset.induction_on with
  | empty => simp [bernoulliThird,bernoulliVariance]
  | cons a s ih =>
    simp only [bernoulliThird,bernoulliVariance,Multiset.map_cons,Multiset.sum_cons] at *
    have ha := hs a (Multiset.mem_cons_self _ _)
    have ha' : a*(1-a)*(1-2*a) ≤ a*(1-a) := by
      have ha0 : 0 ≤ a*(1-a) := mul_nonneg ha.1 (sub_nonneg.mpr ha.2)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (by linarith only [ha.1] : 1-2*a ≤ 1) ha0
    exact add_le_add ha' (ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr)))

#print axioms bernoulliPGF_moments

end KiwiLean.R552

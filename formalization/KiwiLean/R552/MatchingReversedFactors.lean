import KiwiLean.R552.MatchingPositiveFactors
import Mathlib.Algebra.Polynomial.Reverse

/-! # Exact padded, scaled reversal in the vacancy variable

Artificial zero roots account precisely for the matching capacity
unused by a non-saturable graph. Every other root is a negative
reciprocal matched to a positive original linear factor.
-/

set_option autoImplicit false

open Set Finset Polynomial
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

/-- Linear-variable normalization from ABSOLUTE and LINEAR,
where N is the (strictly positive) model top-coefficient scale. -/
def reversedScaled (P : ℝ[X]) (M : ℕ) (N : ℝ) : ℝ[X] :=
  Polynomial.C N⁻¹ * (P.reflect M).comp (Polynomial.C ((M:ℝ)⁻¹)*X)

private theorem linear_factor_degree (a : ℝ) :
    ((1:ℝ[X])+Polynomial.C a*X).natDegree ≤ 1 := by
  simpa only [max_self] using (natDegree_add_le_of_le
    (p := (1:ℝ[X])) (q := Polynomial.C a*X) (m := 1) (n := 1)
    (by simp) (natDegree_mul_le.trans (by simp)))

private theorem prod_linear_degree (s : Multiset ℝ) :
    ((s.map fun a => (1:ℝ[X])+Polynomial.C a*X).prod).natDegree ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons,Multiset.card_cons]
    exact natDegree_mul_le.trans (by have := linear_factor_degree a; omega)

private theorem reflect_linear (a : ℝ) :
    reflect 1 ((1:ℝ[X])+Polynomial.C a*X) = X+Polynomial.C a := by
  simp only [reflect_add,reflect_C_mul,reflect_one, pow_one,reflect_one_X,mul_one]

private theorem reflect_prod_linear (s : Multiset ℝ) :
    reflect s.card (s.map (fun a => (1:ℝ[X])+Polynomial.C a*X)).prod =
      (s.map (fun a => X+Polynomial.C a)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons]
    rw [Nat.add_comm s.card 1,reflect_mul _ _ (linear_factor_degree a) (prod_linear_degree s),
      reflect_linear,ih]

private theorem comp_linear_scale {m : ℝ} (hm : m ≠ 0) (a : ℝ) :
    (X+Polynomial.C a).comp (Polynomial.C m⁻¹*X) =
      Polynomial.C m⁻¹*(X+Polynomial.C (m*a)) := by
  rw [add_comp,X_comp,C_comp,mul_add,← Polynomial.C_mul,← mul_assoc,inv_mul_cancel₀ hm,one_mul]

private theorem comp_prod_linear {m : ℝ} (hm : m ≠ 0) (s : Multiset ℝ) :
    ((s.map (fun a => X+Polynomial.C a)).prod).comp (Polynomial.C m⁻¹*X) =
      (Polynomial.C m⁻¹)^s.card * (s.map (fun a => X+Polynomial.C (m*a))).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,mul_comp,comp_linear_scale hm,ih,pow_succ]
    ring

theorem reversedScaled_factors_of_product {P : ℝ[X]} {s : Multiset ℝ} {M : ℕ} {N : ℝ}
    (hP : P = (s.map (fun a => (1:ℝ[X])+Polynomial.C a*X)).prod)
    (hs : ∀ a ∈ s, 0 ≤ a) (hM : 0 < M) (hcard : s.card ≤ M) (hN : 0 < N) :
    ∃ (ρ : Multiset ℝ) (c : ℝ), ρ.card = M ∧ (∀ r ∈ ρ, 0 ≤ r) ∧ 0 < c ∧
      reversedScaled P M N = Polynomial.C c * (ρ.map (fun r => X+Polynomial.C r)).prod := by
  let m := (M:ℝ)
  let k := M-s.card
  let ρ := Multiset.replicate k (0:ℝ) + s.map (fun a => m*a)
  let c : ℝ := N⁻¹*(m⁻¹)^M
  have hm : 0 < m := by dsimp [m]; exact_mod_cast hM
  have hk : k+s.card = M := Nat.sub_add_cancel hcard
  have hD : P.natDegree ≤ s.card := hP.symm ▸ prod_linear_degree s
  have H : reflect M P = X^k * (s.map (fun a => X+Polynomial.C a)).prod := calc
    _ = reflect (k+s.card) ((1:ℝ[X])*P) := by rw [hk,one_mul]
    _ = reflect k 1 * reflect s.card P := reflect_mul _ _ (by simp) hD
    _ = _ := by rw [reflect_one,hP,reflect_prod_linear]
  refine ⟨ρ,c,?_,?_,by dsimp [c]; positivity,?_⟩
  · simpa only [ρ,Multiset.card_add,Multiset.card_replicate,Multiset.card_map] using hk
  · intro r hr
    rcases Multiset.mem_add.mp hr with hr | hr
    · have h := Multiset.eq_of_mem_replicate hr
      rw [h]
    · obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hr
      exact mul_nonneg hm.le (hs a ha)
  · have Hρ : (ρ.map (fun a => X+Polynomial.C a)).prod =
        X^k*(s.map fun a => X+Polynomial.C (m*a)).prod := by
      simp only [ρ,Multiset.map_add,Multiset.prod_add,Multiset.map_replicate,Multiset.prod_replicate,
        Polynomial.C_0,add_zero,Multiset.map_map,Function.comp_def]
    unfold reversedScaled
    change Polynomial.C N⁻¹ *(reflect M P).comp (Polynomial.C m⁻¹*X) = _
    rw [H,Hρ,mul_comp,X_pow_comp,comp_prod_linear hm.ne',mul_pow]
    dsimp only [c]
    rw [map_mul,map_pow,← hk,pow_add]
    ring

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableEq V]

omit [DecidableEq V] in
theorem realMatchingPolynomial_degree_le {M : ℕ} (hM : Fintype.card V ≤ 2*M) :
    (realMatchingPolynomial G).natDegree ≤ M := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro t ht
  have Hc : Fintype.card V < 2*t := by omega
  classical
  rw [realMatchingPolynomial_eq_map,Polynomial.coeff_map,coeff_matchingPolynomial,
    matchingCount_eq_zero_of_card_lt G Hc,map_zero]

theorem reversedMatching_factors {M : ℕ} {N : ℝ} (hM : 0 < M) (hn : Fintype.card V ≤ 2*M)
    (hN : 0 < N) :
    ∃ (ρ : Multiset ℝ) (c : ℝ), ρ.card = M ∧ (∀ r ∈ ρ, 0 ≤ r) ∧ 0 < c ∧
      reversedScaled (realMatchingPolynomial G) M N =
        Polynomial.C c * (ρ.map (fun r => X+Polynomial.C r)).prod := by
  obtain ⟨s,hs,hcard,hP⟩ := realMatchingPolynomial_factors G
  exact reversedScaled_factors_of_product hP (fun a ha => (hs a ha).le) hM
    (hcard.trans_le (realMatchingPolynomial_degree_le G hn)) hN

theorem reversedScaled_eval {P : ℝ[X]} {M : ℕ} {N z : ℝ}
    (hM : 0 < M) (hz : 0 < z) (hdeg : P.natDegree ≤ M) :
    (reversedScaled P M N).eval z = (z/M)^M * P.eval ((M:ℝ)/z) / N := by
  let x := (M:ℝ)/z
  have hx : 0 < x := div_pos (by exact_mod_cast hM) hz
  let _ : Invertible x := invertibleOfNonzero hx.ne'
  have H := eval₂_reflect_mul_pow (RingHom.id ℝ) x M P hdeg
  rw [Polynomial.eval₂_id,Polynomial.eval₂_id,invOf_eq_inv] at H
  have HE : x⁻¹=z/M := inv_div _ _
  rw [HE] at H
  have hEq : (P.reflect M).eval (z/M) = (z/M)^M * P.eval x := calc
    _ = (x⁻¹)^M * ((P.reflect M).eval (z/M)*x^M) := by
      rw [inv_pow,mul_left_comm,inv_mul_cancel₀ (pow_ne_zero _ hx.ne'),mul_one]
    _ = _ := by rw [H,HE]
  simp only [reversedScaled,eval_mul,eval_C,eval_comp,eval_X]
  rw [show (M:ℝ)⁻¹*z=z/M from (div_eq_inv_mul _ _).symm,hEq]
  change N⁻¹*((z/(M:ℝ))^M * P.eval x) = ((z/(M:ℝ))^M*P.eval x)/N
  exact (div_eq_inv_mul _ _).symm

#print axioms reversedMatching_factors
#print axioms reversedScaled_eval

end KiwiLean.R552

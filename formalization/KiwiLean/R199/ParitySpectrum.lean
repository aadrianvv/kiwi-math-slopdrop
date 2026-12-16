import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A finite Fourier certificate for parity of subset sums

One can work on a finite abelian group, rather than a continuous
torus. A single Fourier coefficient recovers the signed size of
each subset-sum fibre. These signs have no cancellation *within*
a fibre, so taking the largest Fourier sample loses only a factor
of the group order. No real sign representing the parity function
on the generated subgroup is assumed.
-/

namespace KiwiLean.R199.ParitySpectrum

open Finset
noncomputable section

variable {ι G : Type*} [AddCommGroup G]

def Compatible (B : Finset ι) (v : ι → G) : Prop :=
  ∀ S ⊆ B, ∀ T ⊆ B, (∑ i ∈ S, v i) = ∑ i ∈ T, v i → S.card ≡ T.card [MOD 2]

def sample (B : Finset ι) (v : ι → G) (χ : AddChar G ℂ) : ℂ :=
  ∏ i ∈ B, (1 - χ (v i))

private theorem expand (B : Finset ι) (v : ι → G) (χ : AddChar G ℂ) :
    sample B v χ = ∑ S ∈ B.powerset, (-1:ℂ)^S.card * χ (∑ i ∈ S, v i) := by
  classical
  unfold sample
  simp_rw [sub_eq_add_neg]
  rw [prod_one_add]
  refine sum_congr rfl fun S hs => ?_
  clear hs
  rw [prod_neg]
  congr 1
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [prod_insert hx, sum_insert hx, AddChar.map_add_eq_mul, ih]

variable [Fintype G] [DecidableEq G]

private theorem recover (B : Finset ι) (v : ι → G) (x : G) :
    ∑ χ : AddChar G ℂ, sample B v χ * χ (-x) =
      ∑ S ∈ B.powerset with (∑ i ∈ S, v i) = x, (-1:ℂ)^S.card * Fintype.card G := by
  simp_rw [expand, sum_mul, mul_assoc, ← AddChar.map_add_eq_mul]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum, AddChar.sum_apply_eq_ite, ← sub_eq_add_neg]
  simp only [sub_eq_zero, mul_ite, mul_zero]

private theorem fibre_size {B : Finset ι} {v : ι → G} (h : Compatible B v) (x : G) :
    ‖∑ χ : AddChar G ℂ, sample B v χ * χ (-x)‖ =
      ((B.powerset.filter fun S => (∑ i ∈ S, v i) = x).card:ℝ) * Fintype.card G := by
  rw [recover]
  let F := B.powerset.filter fun S => (∑ i ∈ S, v i) = x
  by_cases ne : F.Nonempty
  · obtain ⟨T, ht⟩ := ne
    obtain ⟨t, eqt⟩ := mem_filter.mp ht
    have same : ∀ S ∈ F, (-1:ℂ)^S.card * Fintype.card G = (-1:ℂ)^T.card * Fintype.card G := by
      intro S hs
      obtain ⟨s, eqs⟩ := mem_filter.mp hs
      have par : S.card % 2 = T.card % 2 :=
        h S (mem_powerset.mp s) T (mem_powerset.mp t) (eqs.trans eqt.symm)
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two T.card, par]
    change ‖∑ S ∈ F, (-1:ℂ)^S.card * Fintype.card G‖ = (F.card:ℝ)*Fintype.card G
    rw [sum_congr rfl same, sum_const, nsmul_eq_mul]
    simp [norm_pow]
  · change ‖∑ S ∈ F, (-1:ℂ)^S.card * Fintype.card G‖ = (F.card:ℝ)*Fintype.card G
    simp [not_nonempty_iff_eq_empty.mp ne]

theorem large_sample {B : Finset ι} {v : ι → G} (h : Compatible B v) :
    ∃ χ : AddChar G ℂ, (2:ℝ)^B.card ≤ Fintype.card G * ‖sample B v χ‖ := by
  classical
  obtain ⟨χ, _, max⟩ := exists_max_image univ (fun ψ => ‖sample B v ψ‖) univ_nonempty
  have pos : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have fibre (x : G) :
      ((B.powerset.filter fun S => (∑ i ∈ S, v i) = x).card:ℝ) ≤ ‖sample B v χ‖ := by
    apply le_of_mul_le_mul_right _ pos
    rw [← fibre_size h x]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ψ : AddChar G ℂ, ‖sample B v χ‖ := by
        apply sum_le_sum
        intro ψ hp
        rw [norm_mul, ψ.norm_apply, mul_one]
        exact max ψ hp
      _ = _ := by rw [sum_const, card_univ, AddChar.card_eq, nsmul_eq_mul, mul_comm]
  refine ⟨χ, ?_⟩
  have total := card_eq_sum_card_fiberwise (s := B.powerset) (t := (univ:Finset G))
    (f := fun S => ∑ i ∈ S, v i) (fun _ _ => mem_univ _)
  rw [card_powerset] at total
  have en : (2:ℝ)^B.card = ∑ x : G, ((B.powerset.filter fun S => (∑ i ∈ S, v i) = x).card:ℝ) := by
    exact_mod_cast total
  rw [en]
  exact (sum_le_sum (fun x _ => fibre x)).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])

omit [DecidableEq G] in
private theorem factor_bound (χ : AddChar G ℂ) (x : G) :
    ‖1-χ x‖^2 ≤ 4 * Real.exp (-(‖1+χ x‖^2)/4) := by
  have p := parallelogram_law_with_norm ℂ (1:ℂ) (χ x)
  rw [norm_one, χ.norm_apply] at p
  linarith [Real.add_one_le_exp (-(‖1+χ x‖^2)/4)]

omit [DecidableEq G] in
private theorem aggregate (B : Finset ι) (v : ι → G) (χ : AddChar G ℂ) :
    ‖sample B v χ‖^2 ≤ 4^B.card * Real.exp (-(∑ i ∈ B, ‖1+χ (v i)‖^2)/4) := by
  rw [sample, norm_prod, ← prod_pow, ← sum_neg_distrib, sum_div, Real.exp_sum]
  refine (prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ => factor_bound χ (v i))).trans_eq ?_
  rw [prod_mul_distrib, prod_const]

omit [DecidableEq G] in
theorem phase_certificate {B : Finset ι} {v : ι → G} (h : Compatible B v) :
    ∃ χ : AddChar G ℂ, (∑ i ∈ B, ‖1+χ (v i)‖^2) ≤ 8 * Real.log (Fintype.card G) := by
  classical
  obtain ⟨χ, bound⟩ := large_sample h
  refine ⟨χ, ?_⟩
  let D : ℝ := Fintype.card G
  let t : ℝ := ∑ i ∈ B, ‖1+χ (v i)‖^2
  have hp : 0 < D := by unfold D; exact_mod_cast Fintype.card_pos
  have sq := pow_le_pow_left₀ (by positivity) bound 2
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, show (2:ℝ)^2 = 4 by norm_num] at sq
  have one : 1 ≤ D^2 * Real.exp (-t/4) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4^B.card by positivity)
    rw [mul_one]
    exact sq.trans ((mul_le_mul_of_nonneg_left (aggregate B v χ) (sq_nonneg D)).trans_eq
      (by unfold t; ring))
  have exp : Real.exp 0 ≤ Real.exp (2 * Real.log D - t/4) := by
    rw [Real.exp_zero, sub_eq_add_neg, Real.exp_add, two_mul, Real.exp_add, Real.exp_log hp,
      ← pow_two, ← neg_div]
    exact one
  change t ≤ 8*Real.log D
  linarith [Real.exp_le_exp.mp exp]

end
end KiwiLean.R199.ParitySpectrum

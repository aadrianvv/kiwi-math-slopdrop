import KiwiLean.R199.SignContinuity
import KiwiLean.R199.GSLargeMean

/-!
# R199: toggling one negative prime

Flipping a negative prime p gives an exact relation between sign
means at X and X/p by removing the multiples of p from both sums.
Uniform short-scale continuity converts this to an Euler factor
(p−1)/(p+1) with an explicit error.
-/

namespace KiwiLean.R199.Sign

open Finset Real GSProfile
noncomputable section

variable (h : Sign)

def toggle (P : Finset ℕ) : Sign where
  value n := h.value n * (-1:ℝ)^(∑ p ∈ P, n.factorization p)
  unit n := by
    rcases h.unit n with e|e <;>
      rcases Nat.even_or_odd (∑ p ∈ P, n.factorization p) with he|ho
    all_goals first | simp [e,he.neg_one_pow] | simp [e,ho.neg_one_pow]
  mul m n hm hn := by
    simp only [h.mul m n hm hn,Nat.factorization_mul hm hn,Finsupp.add_apply,sum_add_distrib,
      pow_add]
    ring

@[simp] theorem toggle_empty : h.toggle ∅ = h := by
  cases h
  simp [toggle]

theorem toggle_prime {p : ℕ} (hp : p.Prime) (P : Finset ℕ) :
    (h.toggle P).value p = if p ∈ P then -h.value p else h.value p := by
  simp only [toggle,hp.factorization,Finsupp.single_apply,eq_comm (a := p)]
  rw [sum_ite_eq']
  split <;> simp

theorem toggle_negPrimes {N : ℕ} {P : Finset ℕ} (hP : P ⊆ h.negPrimes N) :
    (h.toggle P).negPrimes N = h.negPrimes N \ P := by
  ext p
  by_cases hp : p ∈ Nat.primesLE N
  · have hh := Nat.prime_of_mem_primesLE hp
    rw [mem_negPrimes,toggle_prime h hh,mem_sdiff,mem_negPrimes]
    by_cases hmem : p ∈ P
    · norm_num [hmem,(h.mem_negPrimes.mp (hP hmem)).2]
    · simp [hmem]
  · simp [mem_negPrimes,hp]

private def nonmultiples (N p : ℕ) := (segment N).filter (fun n => ¬ p ∣ n)

private theorem separate {X : ℝ} (xp : 0 < X) {p : ℕ} (hp : p.Prime) :
    h.avg X - h.value p * h.avg (X/p) / p =
      (∑ n ∈ nonmultiples ⌊X⌋₊ p, h.value n)/X := by
  have he : (∑ n ∈ multiples (segment ⌊X⌋₊) p, h.value n) =
      h.value p * ∑ m ∈ segment ⌊X/p⌋₊, h.value m := by
    rw [segment_mul_sum X hp.pos,mul_sum]
    exact sum_congr rfl fun m hm => h.mul p m hp.ne_zero
      (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hm).1)
  have he' : (∑ n ∈ segment ⌊X⌋₊, h.value n) =
      h.value p * (∑ m ∈ segment ⌊X/p⌋₊, h.value m) +
      (∑ n ∈ nonmultiples ⌊X⌋₊ p, h.value n) := by
    rw [← he]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [avg,avg,he']
  field_simp
  ring

theorem avg_toggle_insert {X : ℝ} (xp : 0 < X) {P : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (out : p ∉ P) (neg : h.value p = -1) :
    (h.toggle P).avg X + (h.toggle P).avg (X/p)/p =
      (h.toggle (insert p P)).avg X - (h.toggle (insert p P)).avg (X/p)/p := by
  have he (n : ℕ) (hn : n ∈ nonmultiples ⌊X⌋₊ p) :
      (h.toggle P).value n = (h.toggle (insert p P)).value n := by
    simp only [toggle,sum_insert out,Nat.factorization_eq_zero_of_not_dvd
      (mem_filter.mp hn).2,zero_add]
  have h₁ := (h.toggle P).separate xp hp
  have h₂ := (h.toggle (insert p P)).separate xp hp
  rw [toggle_prime h hp,ite_eq_right out,neg,neg_one_mul,neg_div,sub_neg_eq_add] at h₁
  rw [toggle_prime h hp,ite_eq_left (mem_insert_self _ _),neg,neg_neg,one_mul] at h₂
  rw [h₁,h₂,sum_congr rfl he]

private theorem continuity_insert {X : ℝ} {C : ℝ} (hc : mass (h.negPrimes ⌊X⌋₊) ≤ C)
    {P : Finset ℕ} (sub : P ⊆ h.negPrimes ⌊X⌋₊) {p : ℕ} (hp : p ∈ h.negPrimes ⌊X⌋₊) :
    |(h.toggle P).avg X - (h.toggle P).avg (X/p)| * log X ≤
      exp (4*C)*(68+4*log p) := by
  have pm := (h.mem_negPrimes.mp hp).1
  have pp : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE pm).pos
  have pn := zero_lt_one.trans_le pp
  have le : (p:ℝ) ≤ X :=
    (Nat.le_floor_iff' (Nat.prime_of_mem_primesLE pm).ne_zero).mp (Nat.le_of_mem_primesLE pm)
  have xp := pn.trans_le le
  have hC : mass ((h.toggle P).negPrimes ⌊X⌋₊) ≤ C := by
    rw [toggle_negPrimes h sub]
    exact (mass_mono sdiff_subset).trans hc
  have hi := (h.toggle P).avg_continuity ((one_le_div pn).mpr le) (div_le_self xp.le pp) hC
  rwa [div_div_cancel₀ xp.ne'] at hi

theorem euler_step {X : ℝ} {C : ℝ} (hc : mass (h.negPrimes ⌊X⌋₊) ≤ C)
    {P : Finset ℕ} (sub : P ⊆ h.negPrimes ⌊X⌋₊) {p : ℕ} (hp : p ∈ h.negPrimes ⌊X⌋₊)
    (out : p ∉ P) :
    |(h.toggle P).avg X - ((p:ℝ)-1)/(p+1)*(h.toggle (insert p P)).avg X| * log X ≤
      2*exp (4*C)*((68+4*log p)/p) := by
  obtain ⟨pm,neg⟩ := h.mem_negPrimes.mp hp
  have pr := Nat.prime_of_mem_primesLE pm
  have pp : (1:ℝ) ≤ p := by exact_mod_cast pr.pos
  have pn := zero_lt_one.trans_le pp
  have le : (p:ℝ) ≤ X :=
    (Nat.le_floor_iff' pr.ne_zero).mp (Nat.le_of_mem_primesLE pm)
  have xp := pn.trans_le le
  have h₁ := h.continuity_insert hc sub hp
  have h₂ := h.continuity_insert hc (insert_subset hp sub) hp
  have h₀ := h.avg_toggle_insert xp pr out neg
  field_simp at h₀
  let a := (h.toggle P).avg X - (h.toggle P).avg (X/p)
  let b := (h.toggle (insert p P)).avg X - (h.toggle (insert p P)).avg (X/p)
  have he : (h.toggle P).avg X - ((p:ℝ)-1)/(p+1)*(h.toggle (insert p P)).avg X =
      (a+b)/(p+1) := by
    unfold a b
    field_simp
    linarith
  rw [he,abs_div,abs_of_pos (show (0:ℝ) < p+1 by positivity),div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (log_nonneg (pp.trans le)))
    pn (by linarith : (p:ℝ) ≤ p+1)).trans ?_
  rw [div_le_iff₀ pn,← mul_div_assoc,div_mul_cancel₀ _ pn.ne']
  change |a| * log X ≤ _ at h₁
  change |b| * log X ≤ _ at h₂
  linarith [mul_le_mul_of_nonneg_right (abs_add_le a b) (log_nonneg (pp.trans le))]

end
end KiwiLean.R199.Sign

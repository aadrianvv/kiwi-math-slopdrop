import KiwiLean.R199.PrimeWindows
import Mathlib.Topology.Algebra.Order.Floor

/-!
# R199 §7: recursive finite sieve

The product model approximates avoidance with absolute error bounded by
`(1 + #P)^r + X * mass(P)^r / r!`. The argument deletes one prime at a
time and lowers the truncation order only in the branch where that
prime divides the integer. This avoids separate inclusion-exclusion
and Bonferroni estimates.
-/

namespace KiwiLean.R199.Sieve

open Finset Filter Real
noncomputable section

def survivors (P : Finset ℕ) (X : ℝ) :=
  (segment ⌊X⌋₊).filter fun n => ∀ p ∈ P, ¬p ∣ n

def survival (P : Finset ℕ) := ∏ p ∈ P, (1 - (p:ℝ)⁻¹)

theorem mem_survivors {P : Finset ℕ} {X : ℝ} {n : ℕ} :
    n ∈ survivors P X ↔ n ∈ segment ⌊X⌋₊ ∧ ∀ p ∈ P, ¬p ∣ n := mem_filter

theorem multiples_survivors {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {p : ℕ} (hp : p.Prime) (hout : p ∉ P) (X : ℝ) :
    (multiples (survivors P X) p).card = (survivors P (X/p)).card := by
  have he : multiples (survivors P X) p = (survivors P (X/p)).image (p*·) := by
    ext n
    rw [multiples,mem_filter,mem_survivors,mem_image]
    constructor
    · rintro ⟨⟨hn,ha⟩,hd⟩
      obtain ⟨m,rfl⟩ := hd
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hn
      refine ⟨m,mem_survivors.mpr ⟨?_,fun q hq h => ha q hq (h.trans (dvd_mul_left _ _))⟩,rfl⟩
      rw [Nat.floor_div_natCast]
      exact mem_Icc.mpr ⟨(Nat.pos_of_mul_pos_left hlo),
        (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm])⟩
    · rintro ⟨m,hm,rfl⟩
      obtain ⟨hm,ha⟩ := mem_survivors.mp hm
      rw [Nat.floor_div_natCast] at hm
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hm
      refine ⟨⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hlo,?_⟩,?_⟩,dvd_mul_right _ _⟩
      · rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hp.pos).mp hhi
      · intro q hq hd
        rcases (hP q hq).dvd_mul.mp hd with hd|hd
        · exact hout (((Nat.prime_dvd_prime_iff_eq (hP q hq) hp).mp hd) ▸ hq)
        · exact ha q hq hd
  rw [he,card_image_of_injective _ (fun _ _ h => Nat.mul_left_cancel hp.pos h)]

theorem survivors_insert {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {p : ℕ} (hp : p.Prime) (hout : p ∉ P) (X : ℝ) :
    ((survivors (insert p P) X).card:ℝ) =
      (survivors P X).card - ((survivors P (X/p)).card:ℝ) := by
  have he : survivors (insert p P) X = (survivors P X).filter (fun n => ¬ p ∣ n) := by
    ext n
    simp only [mem_filter,mem_survivors,forall_mem_insert]
    tauto
  rw [he,← multiples_survivors hP hp hout X,eq_sub_iff_add_eq,add_comm,← Nat.cast_add]
  exact_mod_cast card_filter_add_card_filter_not (s := survivors P X) (p ∣ ·)

theorem survival_bounds {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    exp (-(2 * mass P)) ≤ survival P ∧ survival P ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp [survival,mass]
  | @insert p P hout ih =>
    have hp : (2:ℝ) ≤ p := by exact_mod_cast (hP p (mem_insert_self _ _)).two_le
    obtain ⟨hlo,hhi⟩ := ih (fun q hq => hP q (mem_insert_of_mem hq))
    have ht : (p:ℝ)⁻¹ ≤ 1/2 := by rw [← one_div]; gcongr
    have ht0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
    have hf : exp (-(2 * (p:ℝ)⁻¹)) ≤ 1 - (p:ℝ)⁻¹ := by
      rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*(p:ℝ)⁻¹))
        (show (0:ℝ) ≤ 1-(p:ℝ)⁻¹ by linarith)]
    rw [show survival (insert p P) = (1-(p:ℝ)⁻¹)*survival P by
          simp only [survival,prod_insert hout],
        show mass (insert p P) = (p:ℝ)⁻¹ + mass P by simp only [mass,sum_insert hout],
        mul_add,neg_add,Real.exp_add]
    exact ⟨mul_le_mul hf hlo (exp_pos _).le (by linarith),
      (mul_le_of_le_one_left ((exp_pos _).le.trans hlo) (by linarith)).trans hhi⟩

private theorem powers (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^(n+1) + (n+1:ℝ) * b * a^n ≤ (a+b)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1),pow_succ (a+b) (n+1),Nat.cast_succ]
    have hn : 0 ≤ ((n:ℝ)+1)*b*a^n*b := by positivity
    rw [pow_succ a n] at ih ⊢
    linarith [mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)]

private theorem factorial_step (n : ℕ) {a b X : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ X) :
    X * (a^(n+1) / (n+1).factorial) + X*b * (a^n / n.factorial) ≤
    X * ((b+a)^(n+1) / (n+1).factorial) := by
  have hn : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,add_comm b a]
  field_simp
  linarith [mul_le_mul_of_nonneg_left (powers n ha hb) hx]

theorem sieve_bound (r : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {X : ℝ} (hx : 0 ≤ X) :
    |((survivors P X).card:ℝ) - X * survival P| ≤
      ((P.card:ℝ)+1)^r + X * (mass P^r / r.factorial) := by
  induction r generalizing P X with
  | zero =>
    obtain ⟨hlo,hhi⟩ := survival_bounds hP
    have hp := (exp_pos _).le.trans hlo
    have count : ((survivors P X).card:ℝ) ≤ X :=
      (Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_segment _))).trans (Nat.floor_le hx)
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
    rw [abs_le]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (survivors P X).card]
  | succ r outer =>
    induction P using Finset.induction_on with
    | empty =>
      simp only [survival,prod_empty,mul_one,card_empty,Nat.cast_zero,zero_add,one_pow]
      have he : survivors ∅ X = segment ⌊X⌋₊ := by ext; simp [mem_survivors]
      rw [he,card_segment]
      exact le_trans (abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one X],by linarith [Nat.floor_le hx]⟩
        : |(⌊X⌋₊:ℝ) - X| ≤ 1) (le_add_of_nonneg_right (by have := mass_nonneg ∅; positivity))
    | @insert p P hout ih =>
      have hp := hP p (mem_insert_self _ _)
      have hQ (q : ℕ) (hq : q ∈ P) := hP q (mem_insert_of_mem hq)
      have h₁ := ih hQ
      have h₂ := outer hQ (show 0 ≤ X/p by positivity)
      rw [survivors_insert hQ hp hout X,show survival (insert p P) = (1-(p:ℝ)⁻¹)*survival P by
          simp only [survival,prod_insert hout],
        show mass (insert p P) = (p:ℝ)⁻¹ + mass P by simp only [mass,sum_insert hout],
        card_insert_of_notMem hout,Nat.cast_add,Nat.cast_one]
      have eq (a b : ℝ) : a - b - X * ((1-(p:ℝ)⁻¹)*survival P) =
          (a - X*survival P) - (b - X/p * survival P) := by rw [div_eq_mul_inv]; ring
      rw [eq]
      refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
      have fact := factorial_step r (mass_nonneg P) (show 0 ≤ (p:ℝ)⁻¹ by positivity) hx
      have hpow : ((P.card:ℝ)+1)^(r+1) + ((P.card:ℝ)+1)^r ≤
          ((P.card:ℝ)+1+1)^(r+1) := by
        rw [pow_succ,pow_succ,← mul_add_one]
        gcongr
        linarith
      rw [div_eq_mul_inv X (p:ℝ)]
      linarith

end
end KiwiLean.R199.Sieve

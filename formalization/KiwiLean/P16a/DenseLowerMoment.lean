module

public import KiwiLean.P16a.DenseLowerHarmonic
public import KiwiLean.P16a.Pool

/-! A positive fraction of integers have at least a constant times log log n
distinct prime factors. The second moment only needs the upper bound for
multiples of each pair of distinct primes. -/
@[expose] public section
namespace KiwiLean.P16a.Dense
open Finset Filter Real
open scoped Nat.Prime
noncomputable section

def multiples (n d : ℕ) := (Icc 1 n).filter (fun x => d ∣ x)

lemma multiples_card (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (multiples n d).card = n / d := by
  have he : multiples n d = (Icc 1 (n/d)).image (fun x => x * d) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      obtain ⟨hx₁,hxn⟩ := mem_Icc.mp hx
      obtain ⟨j,rfl⟩ := h
      rw [mul_comm] at hxn
      exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hx₁,
        (Nat.le_div_iff_mul_le hd).mpr hxn⟩,mul_comm _ _⟩
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨hj₁,hjn⟩ := mem_Icc.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hj₁ hd,
        (Nat.le_div_iff_mul_le hd).mp hjn⟩,dvd_mul_left _ _⟩
  rw [he, card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hd h),
    Nat.card_Icc,Nat.add_sub_cancel]

private def hit (p x : ℕ) : ℝ := if p ∣ x then 1 else 0

private def load (n x : ℕ) := ∑ p ∈ Nat.primesLE n, hit p x

private lemma load_le {n x : ℕ} (hx : x ∈ Icc 1 n) :
    load n x ≤ (x.primeFactors.card : ℝ) := by
  unfold load hit
  rw [sum_boole]
  refine Nat.cast_le.mpr (card_le_card fun p hp => ?_)
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1,
    (mem_filter.mp hp).2, (Nat.ne_of_gt (mem_Icc.mp hx).1)⟩

private lemma sum_hit (n : ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ x ∈ Icc 1 n, hit p x = (↑(n / p) : ℝ) := by
  unfold hit
  rw [sum_boole, ← multiples_card n hp]
  rfl

private lemma first (n : ℕ) :
    (n:ℝ) * harmonic n / 2 ≤ ∑ x ∈ Icc 1 n, load n x := by
  unfold harmonic load
  rw [sum_comm,mul_sum,div_eq_mul_inv,sum_mul]
  refine sum_le_sum fun p hp => ?_
  have hpos := (Nat.prime_of_mem_primesLE hp).pos
  have h₁ := Nat.div_pos (Nat.le_of_mem_primesLE hp) hpos
  have h₂ : n ≤ 2 * (n/p) * p := by
    have := Nat.lt_div_mul_add (a := n) hpos
    have hh := Nat.mul_le_mul_right p (show 1 ≤ n / p from h₁)
    rw [mul_assoc]
    omega
  rw [← div_eq_mul_inv,sum_hit n hpos]
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hpos
  rw [← div_eq_mul_inv, div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_le_iff₀ hp', mul_comm _ 2]
  exact_mod_cast h₂

private lemma pair (n : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ∑ x ∈ Icc 1 n, hit p x * hit q x ≤
      (n:ℝ) * (p:ℝ)⁻¹ * (q:ℝ)⁻¹ + (if p = q then (n:ℝ) * (p:ℝ)⁻¹ else 0) := by
  by_cases h : p = q
  · subst q
    have he (x : ℕ) : hit p x * hit p x = hit p x := by unfold hit; split <;> simp
    simp_rw [he]
    rw [sum_hit n hp.pos, ite_eq_left trivial]
    refine le_trans (Nat.cast_div_le (α := ℝ)) ?_
    rw [div_eq_mul_inv]
    exact le_add_of_nonneg_left (by positivity)
  have he (x : ℕ) : hit p x * hit q x = hit (p*q) x := by
    have hd : p*q ∣ x ↔ p ∣ x ∧ q ∣ x :=
      ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
       fun h' => ((Nat.coprime_primes hp hq).mpr h).mul_dvd_of_dvd_of_dvd h'.1 h'.2⟩
    simp [hit,hd,ite_and]
    split_ifs <;> simp_all
  simp_rw [he]
  rw [sum_hit n (Nat.mul_pos hp.pos hq.pos), ite_eq_right h, add_zero]
  refine le_trans (Nat.cast_div_le (α := ℝ)) ?_
  rw [Nat.cast_mul, div_eq_mul_inv, mul_inv, mul_assoc]

private lemma second (n : ℕ) (h : 1 ≤ harmonic n) :
    ∑ x ∈ Icc 1 n, (load n x)^2 ≤ 2 * n * (harmonic n)^2 := by
  let P := Nat.primesLE n
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ x ∈ Icc 1 n, hit p x * hit q x := by
      unfold load
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ p ∈ P, ((n:ℝ) * (p:ℝ)⁻¹ * harmonic n + (n:ℝ) * (p:ℝ)⁻¹) := by
      refine sum_le_sum fun p hp => ?_
      refine (sum_le_sum (fun q hq => pair n (Nat.prime_of_mem_primesLE hp)
        (Nat.prime_of_mem_primesLE hq))).trans_eq ?_
      rw [sum_add_distrib, ← mul_sum, sum_ite_eq, ite_eq_left hp]
      rfl
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum]
      change (n:ℝ) * harmonic n * harmonic n + (n:ℝ) * harmonic n ≤ _
      linarith only [mul_le_mul_of_nonneg_left h
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (by linarith : 0 ≤ harmonic n))]

private lemma many (n : ℕ) (h : 1 ≤ harmonic n) :
    (n:ℝ) / 32 ≤ (#{x ∈ Icc 1 n | harmonic n / 4 ≤ load n x} : ℝ) := by
  let H := harmonic n
  have hp : 0 < H := by unfold H; linarith
  have hi (x : ℕ) : 16 * H * load n x ≤ 4 * H^2 + (load n x)^2 +
      64 * H^2 * (if H / 4 ≤ load n x then 1 else 0) := by
    split
    · linarith only [sq_nonneg (load n x - 8*H),sq_nonneg H]
    · rename_i hn
      linarith only [mul_lt_mul_of_pos_left (lt_of_not_ge hn) hp,sq_nonneg (load n x)]
  have he := sum_le_sum (s := Icc 1 n) fun i _ => hi i
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc,
    Nat.add_sub_cancel, ← mul_sum, sum_boole] at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  unfold H at *
  linarith only [he,second n h, mul_le_mul_of_nonneg_left (first n) hp.le]

theorem from_harmonic {n t : ℕ} (ht : 1 ≤ t) (hk : 32 * (π n + t) ≤ n)
    (h : 1 ≤ harmonic n) : harmonic n / 4 ≤ (f (π n+t) n : ℝ) := by
  have hc : π n + t ≤ #{x ∈ Icc 1 n | harmonic n / 4 ≤ load n x} := by
    refine Nat.cast_le (α := ℝ) |>.mp (le_trans ?_ (many n h))
    rw [le_div_iff₀' (by norm_num : (0:ℝ) < 32)]
    exact_mod_cast hk
  obtain ⟨A,hA,hAc⟩ := exists_subset_card_eq hc
  obtain ⟨P,hP,_,hpos⟩ := f_spec (show π n < π n + t by omega)
    A (hA.trans (filter_subset _ _)) hAc
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_lt_of_lt hpos)
  obtain ⟨ha,hs⟩ := mem_supported.mp hx
  obtain ⟨hi,hl⟩ := mem_filter.mp (hA ha)
  exact (hl.trans (load_le hi)).trans (Nat.cast_le.mpr ((card_le_card hs).trans_eq hP))

end
end KiwiLean.P16a.Dense

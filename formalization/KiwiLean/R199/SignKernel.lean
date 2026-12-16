import KiwiLean.R199.RealSigns
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# R199: signed divisor kernel

For a completely multiplicative sign h, the Möbius transform g has
the explicit formula g(n)=h(n)∏_{p∣n}(1−h(p)). We use the divisor
identity and its nonnegative majorant, keeping all floors visible.
-/

namespace KiwiLean.R199

open Finset
noncomputable section

theorem segment_mul_sum (X : ℝ) {d : ℕ} (hd : 0 < d) (f : ℕ → ℝ) :
    (∑ n ∈ multiples (segment ⌊X⌋₊) d, f n) =
      ∑ m ∈ segment ⌊X/d⌋₊, f (d*m) := by
  rw [Nat.floor_div_natCast]
  have he : multiples (segment ⌊X⌋₊) d = (segment (⌊X⌋₊/d)).image (d*·) := by
    ext n
    rw [multiples,mem_filter,mem_image]
    constructor
    · rintro ⟨hn,hdiv⟩
      obtain ⟨m,rfl⟩ := hdiv
      obtain ⟨lo,hi⟩ := mem_Icc.mp hn
      refine ⟨m,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left lo,?_⟩,rfl⟩
      exact (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])
    · rintro ⟨m,hm,rfl⟩
      obtain ⟨lo,hi⟩ := mem_Icc.mp hm
      refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hd lo,?_⟩,dvd_mul_right _ _⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp hi
  rw [he,sum_image (fun _ _ _ _ h => Nat.mul_left_cancel hd h)]

theorem divisor_pairs (X : ℝ) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ segment ⌊X⌋₊, ∑ d ∈ n.divisors, f d n) =
      ∑ d ∈ segment ⌊X⌋₊, ∑ m ∈ segment ⌊X/d⌋₊, f d (d*m) := by
  have he (n : ℕ) (hn : n ∈ segment ⌊X⌋₊) :
      n.divisors = (segment ⌊X⌋₊).filter (· ∣ n) := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hn
    ext d
    rw [Nat.mem_divisors,mem_filter]
    exact ⟨fun h => ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.1 lo,
      (Nat.le_of_dvd lo h.1).trans hi⟩,h.1⟩,fun h => ⟨h.2,Nat.one_le_iff_ne_zero.mp lo⟩⟩
  calc
    _ = ∑ n ∈ segment ⌊X⌋₊, ∑ d ∈ segment ⌊X⌋₊, if d ∣ n then f d n else 0 := by
      exact sum_congr rfl fun n hn => by rw [he n hn,sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter]
      exact segment_mul_sum X (mem_Icc.mp hd).1 (f d)

namespace Sign

open ArithmeticFunction
open scoped ArithmeticFunction.zeta

variable (h : Sign)

def avg (X : ℝ) := (∑ n ∈ segment ⌊X⌋₊, h.value n) / X

@[simp] theorem avg_nat (N : ℕ) : h.avg N = h.mean N := by
  simp [avg,mean]

theorem abs_value (n : ℕ) : |h.value n| = 1 := by
  rcases h.unit n with e|e <;> simp [e]

theorem avg_abs_le_one {X : ℝ} (hx : 0 < X) : |h.avg X| ≤ 1 := by
  rw [avg,abs_div,abs_of_pos hx,div_le_one hx]
  exact (abs_sum_le_sum_abs _ _).trans (by simp [h.abs_value,card_segment,Nat.floor_le hx.le])

def major (n : ℕ) := ∏ p ∈ n.primeFactors, (1-h.value p)

theorem major_nonneg (n : ℕ) : 0 ≤ h.major n := by
  apply prod_nonneg
  intro p _
  rcases h.unit p with e|e <;> norm_num [e]

def kernel (n : ℕ) := h.value n * h.major n

theorem abs_kernel (n : ℕ) : |h.kernel n| = h.major n := by
  rw [kernel,abs_mul,h.abs_value,abs_of_nonneg (h.major_nonneg n),one_mul]

private def arith (f : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else f n,by simp⟩

private theorem arith_eval (f : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) : arith f n = f n := ite_eq_right hn

private theorem arith_value : (arith h.value).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by rw [arith_eval _ one_ne_zero,h.one],?_⟩
  intro a b ha hb _
  rw [arith_eval _ ha,arith_eval _ hb,arith_eval _ (Nat.mul_ne_zero ha hb),h.mul a b ha hb]

private theorem arith_kernel : (arith h.kernel).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [arith,kernel,h.one,major],?_⟩
  intro a b ha hb hc
  rw [arith_eval _ ha,arith_eval _ hb,arith_eval _ (Nat.mul_ne_zero ha hb)]
  simp only [kernel,major,h.mul a b ha hb,Nat.primeFactors_mul ha hb,
    prod_union hc.disjoint_primeFactors]
  ring

private theorem kernel_zeta : arith h.kernel * (ζ : ArithmeticFunction ℝ) = arith h.value := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (h.arith_kernel.mul isMultiplicative_zeta.natCast) _ h.arith_value).mpr
  intro p k hp
  rw [coe_mul_zeta_apply,Nat.sum_divisors_prime_pow hp,arith_eval _ (pow_ne_zero _ hp.ne_zero)]
  induction k with
  | zero => simp [arith,kernel,h.one,major]
  | succ k ih =>
    rw [sum_range_succ,ih,arith_eval _ (pow_ne_zero _ hp.ne_zero),kernel,major,
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp,prod_singleton,pow_succ,
      h.mul _ _ (pow_ne_zero _ hp.ne_zero) hp.ne_zero]
    rcases h.unit p with e|e <;> rw [e] <;> ring

theorem kernel_inversion {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, h.kernel d = h.value n := by
  have he := congrArg (fun f : ArithmeticFunction ℝ => f n) h.kernel_zeta
  rw [coe_mul_zeta_apply,arith_eval _ hn] at he
  refine (sum_congr rfl fun d hd => ?_).trans he
  exact (arith_eval _ (Nat.pos_of_mem_divisors hd).ne').symm

theorem avg_kernel (X : ℝ) :
    h.avg X = ∑ d ∈ segment ⌊X⌋₊, h.kernel d * ((⌊X/d⌋₊:ℝ) / X) := by
  have hf := divisor_pairs X (fun d _ => h.kernel d)
  simp only [sum_const,nsmul_eq_mul,card_segment] at hf
  unfold avg
  have he : (∑ n ∈ segment ⌊X⌋₊, h.value n) = ∑ n ∈ segment ⌊X⌋₊, ∑ d ∈ n.divisors, h.kernel d :=
    sum_congr rfl fun _ hn => (h.kernel_inversion (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1)).symm
  rw [he,hf,sum_div]
  exact sum_congr rfl fun _ _ => by ring

end Sign
end
end KiwiLean.R199

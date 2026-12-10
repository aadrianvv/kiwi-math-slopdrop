module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact medium-degree certificate arithmetic

The verifier packs nonnegative coefficients into base-`B` integers. Each
convolution coefficient is bounded before digit extraction, so no carry
can corrupt the sum. Subsequent inequalities track each directed rounding.
-/

@[expose] public section
namespace KiwiLean.AuditC3

open Finset

/-- Little-endian encoding of the first `len` coefficients. -/
def packCoeffs (B len : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range len, f i * B^i

/-- The finite convolution of two coefficient arrays. -/
def packedConvolution (lf : ℕ) (f : ℕ → ℕ) (lg : ℕ) (g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ p ∈ (range lf ×ˢ range lg).filter (fun p => p.1+p.2=k), f p.1 * g p.2

private theorem packCoeffs_succ (B len : ℕ) (f : ℕ → ℕ) :
    packCoeffs B (len+1) f = B * packCoeffs B len (fun i => f (i+1)) + f 0 := by
  rw [packCoeffs, sum_range_succ', packCoeffs, mul_sum]
  simp only [pow_zero, mul_one, pow_succ]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

private theorem digit_packCoeffs {B len k : ℕ} (hB : 0 < B) (f : ℕ → ℕ)
    (hf : ∀ i < len, f i < B) (hk : k < len) :
    (packCoeffs B len f / B^k) % B = f k := by
  induction len generalizing k f with
  | zero => omega
  | succ len ih =>
    rw [packCoeffs_succ]
    have h0 := hf 0 (Nat.zero_lt_succ _)
    cases k with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hB,
        Nat.div_eq_of_lt h0, Nat.add_zero]
      exact ih _ (fun i hi => hf (i+1) (by omega)) (by omega)

private theorem packCoeffs_mul (B lf lg : ℕ) (f g : ℕ → ℕ) :
    packCoeffs B lf f * packCoeffs B lg g = packCoeffs B (lf+lg) (packedConvolution lf f lg g) := by
  have hmaps (p : ℕ × ℕ) (hp : p ∈ range lf ×ˢ range lg) : p.1+p.2 ∈ range (lf+lg) := by
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    simp only [mem_range] at h1 h2 ⊢
    omega
  unfold packCoeffs
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [← sum_product (range lf) (range lg) (fun p : ℕ × ℕ =>
    f p.1 * B^p.1 * (g p.2 * B^p.2))]
  calc
    _ = ∑ p ∈ range lf ×ˢ range lg, (f p.1 * g p.2) * B^(p.1+p.2) := by
      apply sum_congr rfl
      intro p _
      rw [pow_add]
      ring
    _ = ∑ k ∈ range (lf+lg), ∑ p ∈
        (range lf ×ˢ range lg).filter (fun p => p.1+p.2=k), (f p.1 * g p.2) * B^(p.1+p.2) :=
      (sum_fiberwise_of_maps_to hmaps _).symm
    _ = _ := by
      apply sum_congr rfl
      intro k _
      rw [packedConvolution, sum_mul]
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]

/-- A coefficient is bounded by the total weight of the first array times
a uniform bound on entries in the second array. -/
theorem packedConvolution_le (lf lg : ℕ) (f g : ℕ → ℕ) (M k : ℕ)
    (hg : ∀ j < lg, g j ≤ M) :
    packedConvolution lf f lg g k ≤ (∑ i ∈ range lf, f i)*M := by
  let fiber := (range lf ×ˢ range lg).filter (fun p : ℕ × ℕ => p.1+p.2=k)
  have hinj : Set.InjOn Prod.fst (fiber : Set (ℕ×ℕ)) := by
    intro p hp q hq he
    have h1 := (mem_filter.mp (Finset.mem_coe.mp hp)).2
    have h2 := (mem_filter.mp (Finset.mem_coe.mp hq)).2
    exact Prod.ext he (by omega)
  have hsub : fiber.image Prod.fst ⊆ range lf := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact (mem_product.mp (mem_filter.mp hp).1).1
  calc
    packedConvolution lf f lg g k ≤ ∑ p ∈ fiber, f p.1*M := by
      apply sum_le_sum
      intro p hp
      exact Nat.mul_le_mul_left _ (hg _ (mem_range.mp (mem_product.mp (mem_filter.mp hp).1).2))
    _ = ∑ i ∈ fiber.image Prod.fst, f i*M := (sum_image (f := fun i => f i*M) hinj).symm
    _ ≤ ∑ i ∈ range lf, f i*M := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    _ = _ := (sum_mul _ _ _).symm

/-- Carry-free integer multiplication extracts the actual convolution coefficient. -/
theorem packedConvolution_digit {B lf lg k : ℕ} (hB : 0 < B) (f g : ℕ → ℕ)
    (hk : k < lf+lg) (hb : ∀ j < lf+lg, packedConvolution lf f lg g j < B) :
    ((packCoeffs B lf f * packCoeffs B lg g) / B^k) % B = packedConvolution lf f lg g k := by
  rw [packCoeffs_mul]
  exact digit_packCoeffs hB _ hb hk

/-- Reversing the first array extracts the moments at offset `n`. -/
theorem packedConvolution_reverse (len size n : ℕ) (p b : ℕ → ℕ)
    (hsize : n+len ≤ size) :
    packedConvolution len (fun i => p (len-1-i)) size b (len-1+n) =
      ∑ i ∈ range len, p i * b (n+i) := by
  unfold packedConvolution
  symm
  apply sum_bij (fun i _ => (len-1-i,n+i))
  · intro i hi
    have hi' := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_range.mpr (by omega)⟩, by omega⟩
  · intro i _ j _ he
    have := congrArg Prod.snd he
    omega
  · intro q hq
    obtain ⟨hmem,hsum⟩ := mem_filter.mp hq
    obtain ⟨h1,_⟩ := mem_product.mp hmem
    have hq1 := mem_range.mp h1
    refine ⟨len-1-q.1, mem_range.mpr (by omega), ?_⟩
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · intro i hi
    have hi' := mem_range.mp hi
    dsimp
    rw [show len-1-(len-1-i) = i by omega]

/-- The tested digit is the dot product of the original reference coefficients
with the shifted beta floors. The convolution bound makes the encoding carry-free. -/
theorem packedMoments_digit {B len size n M : ℕ} (hB : 0 < B) (hlen : 0 < len)
    (p b : ℕ → ℕ) (hsize : n+len ≤ size) (hb : ∀ i < size, b i ≤ M)
    (hbound : (∑ i ∈ range len, p i)*M < B) :
    ((packCoeffs B len (fun i => p (len-1-i)) * packCoeffs B size b) /
      B^(len-1+n)) % B = ∑ i ∈ range len, p i * b (n+i) := by
  have hcarry (j : ℕ) :
      packedConvolution len (fun i => p (len-1-i)) size b j < B := by
    apply (packedConvolution_le len size _ _ M j hb).trans_lt
    rwa [sum_range_reflect]
  rw [packedConvolution_digit hB _ _ (by omega) (fun j _ => hcarry j),
    packedConvolution_reverse len size n p b hsize]

/-- Python's nonnegative integer division, interpreted as a lower bound. -/
theorem nat_div_enclosure {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a d : ℕ) (hd : 0 < d) :
    ((a/d : ℕ) : K) ≤ (a:K)/(d:K) ∧ (a:K)/(d:K) < ((a/d : ℕ):K)+1 := by
  have hdK : (0:K) < d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hdK).mpr
    exact_mod_cast Nat.div_mul_le_self a d
  · apply (div_lt_iff₀ hdK).mpr
    exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self (a/d)) hd

/-- Integer ceiling used for the positive tail bound. -/
theorem nat_div_ceil_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a d : ℕ) (hd : 0 < d) :
    (a:K)/(d:K) ≤ (((a+d-1)/d : ℕ):K) := by
  have hdK : (0:K) < d := by exact_mod_cast hd
  apply (div_le_iff₀ hdK).mpr
  have hlt := Nat.lt_mul_of_div_lt (Nat.lt_succ_self ((a+d-1)/d)) hd
  rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hlt
  exact_mod_cast (show a ≤ ((a+d-1)/d)*d by omega)

/-- Denominator used to compute the scaled beta coefficients. -/
def betaDenominator (D n : ℕ) : ℕ := (n+D+1) * (n+D).choose D

theorem betaDenominator_pos (D n : ℕ) : 0 < betaDenominator D n :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.choose_pos (by omega))

/-- Equality with the factorial normalization of the exact beta integral. -/
theorem betaDenominator_reciprocal (D n : ℕ) :
    (1:ℚ)/(betaDenominator D n : ℚ) =
      (D.factorial : ℚ) * (n.factorial : ℚ) / ((D+n+1).factorial : ℚ) := by
  have he : betaDenominator D n * D.factorial * n.factorial = (D+n+1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show D ≤ n+D by omega)
    rw [show n+D-D = n by omega] at h
    unfold betaDenominator
    rw [show D+n+1 = n+D+1 by omega, Nat.factorial_succ]
    rw [mul_assoc (n+D+1), mul_assoc (n+D+1), h]
  have hd : (0:ℚ) < (betaDenominator D n : ℚ) := by exact_mod_cast betaDenominator_pos D n
  have hf : (0:ℚ) < ((D+n+1).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
  apply (div_eq_div_iff hd.ne' hf.ne').mpr
  have he' : (betaDenominator D n:ℚ)*(D.factorial:ℚ)*(n.factorial:ℚ) =
      ((D+n+1).factorial:ℚ) := by exact_mod_cast he
  rw [one_mul, ← he']
  ring

/-- The verifier's unrounded scaled moment in rational arithmetic. -/
def scaledBetaMoment (S D len n : ℕ) (p : ℕ → ℕ) : ℚ :=
  ∑ i ∈ range len, (p i:ℚ)*((S:ℚ)/betaDenominator D (n+i))

/-- Floors of the scaled beta factors give `U ≤ S M ≤ U+C`. -/
theorem scaledBetaMoment_enclosure (S D len n : ℕ) (p : ℕ → ℕ) :
    let U := ∑ i ∈ range len, p i * (S/betaDenominator D (n+i))
    let C := ∑ i ∈ range len, p i
    (U:ℚ) ≤ scaledBetaMoment S D len n p ∧ scaledBetaMoment S D len n p ≤ (U+C:ℕ) := by
  intro U C
  dsimp only [U,C]
  push_cast
  unfold scaledBetaMoment
  constructor
  · apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      (nat_div_enclosure (K := ℚ) S _ (betaDenominator_pos _ _)).1 (by positivity)
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    calc
      _ ≤ (p i:ℚ)*(((S/betaDenominator D (n+i) : ℕ):ℚ)+1) :=
        mul_le_mul_of_nonneg_left
          (nat_div_enclosure (K := ℚ) S _ (betaDenominator_pos _ _)).2.le (by positivity)
      _ = _ := by ring

/-- Dividing a retained scaled moment by `k` and flooring costs at most
`C+1` units of error. The indexing starts at `k=1`. -/
theorem retainedLog_enclosure (N C : ℕ) (lo : ℕ → ℕ) (scaledMoment : ℕ → ℝ)
    (hm : ∀ k < N, (lo k:ℝ) ≤ scaledMoment k ∧ scaledMoment k ≤ (lo k:ℝ)+C) :
    let L := ∑ k ∈ range N, lo k/(k+1)
    (L:ℝ) ≤ (∑ k ∈ range N, scaledMoment k/(k+1:ℕ)) ∧
      (∑ k ∈ range N, scaledMoment k/(k+1:ℕ)) ≤ (L+N*(C+1):ℕ) := by
  intro L
  dsimp only [L]
  push_cast
  constructor
  · apply sum_le_sum
    intro k hk
    have hd := (nat_div_enclosure (K := ℝ) (lo k) (k+1) (by omega)).1
    have hk0 : (0:ℝ) < ((k+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos k
    simpa only [Nat.cast_add, Nat.cast_one] using
      hd.trans (div_le_div_of_nonneg_right (hm k (mem_range.mp hk)).1 hk0.le)
  · have hconst : (N:ℝ)*((C:ℝ)+1) = ∑ _ ∈ range N, ((C:ℝ)+1) := by simp
    rw [hconst, ← sum_add_distrib]
    apply sum_le_sum
    intro k hk
    have hk0 : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
    have hdiv : (C:ℝ)/((k+1:ℕ):ℝ) ≤ C := (div_le_iff₀ hk0).mpr (by
      have h := mul_nonneg (show (0:ℝ) ≤ C by positivity) (show (0:ℝ) ≤ k by positivity)
      push_cast
      linarith)
    have hr := (nat_div_enclosure (K := ℝ) (lo k) (k+1) (by omega)).2
    have ht : scaledMoment k/((k+1:ℕ):ℝ) ≤
        (((lo k/(k+1):ℕ):ℝ) + ((C:ℝ)+1)) := by
      calc
        _ ≤ ((lo k:ℝ)+C)/((k+1:ℕ):ℝ) :=
          div_le_div_of_nonneg_right (hm k (mem_range.mp hk)).2 hk0.le
        _ = _ := add_div _ _ _
        _ ≤ _ := by linarith only [hr,hdiv]
    simpa only [Nat.cast_add, Nat.cast_one] using ht

/-- The analytic tail enclosure and the ceiling of its rational bound combine
with the integer floors of the retained terms. -/
theorem roundedLog_enclosure (N C a d : ℕ) (hd : 0 < d) (lo : ℕ → ℕ)
    (scaledMoment : ℕ → ℝ) {scaledLog : ℝ}
    (hm : ∀ k < N, (lo k:ℝ) ≤ scaledMoment k ∧ scaledMoment k ≤ (lo k:ℝ)+C)
    (hL : (∑ k ∈ range N, scaledMoment k/(k+1:ℕ)) ≤ scaledLog)
    (hU : scaledLog ≤ (∑ k ∈ range N, scaledMoment k/(k+1:ℕ)) + (a:ℝ)/d) :
    let L := ∑ k ∈ range N, lo k/(k+1)
    (L:ℝ) ≤ scaledLog ∧ scaledLog ≤ (L+N*(C+1)+(a+d-1)/d:ℕ) := by
  intro L
  have he := retainedLog_enclosure N C lo scaledMoment hm
  have hc := nat_div_ceil_bound (K := ℝ) a d hd
  refine ⟨he.1.trans hL, ?_⟩
  exact hU.trans (by simpa only [Nat.cast_add] using add_le_add he.2 hc)

/-- A strictly positive verifier margin implies the strict real tangent
bound for every nonnegative profile of the prescribed mass. The cost floor
is signed, so its subtraction is safe also for negative potentials. -/
theorem roundedTangent_lt_target (E : Finset ℕ)
    (m : ℕ) (c : ℕ → ℝ) (c₀ : ℕ → ℕ) (L cost : ℕ → ℝ)
    (base M₀ target S : ℝ) (hS : 0 < S)
    (momentLo competition : ℤ) (Llo Lhi : ℕ → ℤ)
    (hc : ∀ e ∈ E, 0 ≤ c e) (hmass : ∑ e ∈ E, c e = m)
    (hM : (momentLo:ℝ) ≤ S*M₀)
    (hLo : ∀ e ∈ E, (Llo e:ℝ) ≤ S*L e)
    (hHi : ∀ e ∈ E, S*L e ≤ (Lhi e:ℝ))
    (hcomp : ∀ e ∈ E, Lhi e - ⌊S*cost e⌋ ≤ competition)
    (hround : ⌈S*base⌉ - momentLo -
        (∑ e ∈ E, (c₀ e:ℤ)*Llo e) + (m:ℤ)*competition < ⌊S*target⌋) :
    base - M₀ - (∑ e ∈ E, (c₀ e:ℝ)*L e) + ∑ e ∈ E, c e*(L e-cost e) < target := by
  have hB := Int.le_ceil (S*base)
  have hT := Int.floor_le (S*target)
  have hround' :
      (⌈S*base⌉:ℝ) - (momentLo:ℝ) -
        (∑ e ∈ E, (c₀ e:ℝ)*(Llo e:ℝ)) + (m:ℝ)*(competition:ℝ) <
          (⌊S*target⌋:ℝ) := by exact_mod_cast hround
  have hRef : (∑ e ∈ E, (c₀ e:ℝ)*(Llo e:ℝ)) ≤
      S*(∑ e ∈ E, (c₀ e:ℝ)*L e) := by
    rw [mul_sum]
    apply sum_le_sum
    intro e he
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hLo e he) (by positivity)
  have hComp : S*(∑ e ∈ E, c e*(L e-cost e)) ≤ (m:ℝ)*(competition:ℝ) := by
    rw [mul_sum, ← hmass, sum_mul]
    apply sum_le_sum
    intro e he
    have hf := Int.floor_le (S*cost e)
    have hcp : (Lhi e:ℝ) - (⌊S*cost e⌋:ℝ) ≤ (competition:ℝ) := by exact_mod_cast hcomp e he
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hc e he)
    rw [mul_sub]
    linarith only [hf,hcp,hHi e he]
  apply (mul_lt_mul_iff_of_pos_left hS).mp
  rw [mul_add, mul_sub, mul_sub]
  linarith only [hB,hM,hRef,hComp,hround',hT]

/-- Python's signed rational floor and ceiling are the mathematical ones. -/
theorem rat_rounding_eq (x : ℚ) :
    ⌊(x:ℝ)⌋ = x.num / x.den ∧ ⌈(x:ℝ)⌉ = -(-x.num / x.den) := by
  rw [Rat.floor_cast, Rat.ceil_cast, Rat.floor_def', Rat.ceil_def']
  exact ⟨rfl,rfl⟩

set_option exponentiation.threshold 1024 in
/-- The source bit width has more than enough room for all convolution bins. -/
theorem replay_carry_bound {C : ℕ} (hC : C ≤ 40^40) : C*2^384 < 2^640 := by
  have hC' : C ≤ 2^(6*40) := hC.trans (by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _)
  apply (Nat.mul_le_mul_right (2^384) hC').trans_lt
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by decide)

/-- The source allocates enough beta floors for every moment up to `40*256`. -/
theorem replay_beta_slots {n len : ℕ} (hn : n ≤ 40*256) (hlen : len ≤ 40*40+1) :
    n+len ≤ 40*256+40*40+1 := by omega

#print axioms packedConvolution_digit
#print axioms packedConvolution_reverse
#print axioms scaledBetaMoment_enclosure
#print axioms roundedLog_enclosure
#print axioms roundedTangent_lt_target

end KiwiLean.AuditC3

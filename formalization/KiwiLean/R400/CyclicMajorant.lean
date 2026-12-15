module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# R400: cyclic folding of the nonnegative majorant

These lemmas justify the folding and terminal geometric sum in §6 given a
nonnegative Laurent majorant. The coefficients are extended nonnegative reals,
so the rearrangements are Tonelli identities. Finiteness is forced by any
finite certified cap rather than silently assumed when reindexing sums.
-/

namespace KiwiLean.R400
open Finset ENNReal NNReal

/-- The nonnegative-integer ceiling used for scale and divisor rounding.
Unlike floor division this upper bounds the quotient when a remainder occurs. -/
def upwardDiv (numerator denominator : ℕ) : ℕ :=
  numerator / denominator + if numerator % denominator = 0 then 0 else 1

/-- Cyclic fixed-point multiplication followed by division by a supplied
positive integer, with one upward rounding per output. -/
def roundedCyclicDiv {m : ℕ} [NeZero m] (scale divisor : ℕ)
    (a b : ZMod m → ℕ) (r : ZMod m) : ℕ :=
  upwardDiv (∑ j : ZMod m, a j * b (r - j)) (scale * divisor)

def roundedCyclicPower {m : ℕ} [NeZero m] (scale : ℕ) (row : ZMod m → ℕ) (d : ℕ → ℕ) :
    ℕ → ZMod m → ℕ
  | 0 => fun r => if r = 0 then scale else 0
  | k + 1 => roundedCyclicDiv scale (d (k + 1)) (roundedCyclicPower scale row d k) row

noncomputable section

/-- Add all Laurent coefficients with the indicated residue. -/
def foldLaurent (m : ℕ) (a : ℤ → ℝ≥0∞) (r : ZMod m) : ℝ≥0∞ :=
  ∑' k : ℤ, if (k : ZMod m) = r then a k else 0

def laurentConvolution (a b : ℤ → ℝ≥0∞) (n : ℤ) : ℝ≥0∞ :=
  ∑' k : ℤ, a k * b (n - k)

/-- Cyclic convolution of two arrays indexed by their residue classes. -/
def cyclicConvolution {m : ℕ} [NeZero m] (a b : ZMod m → ℝ≥0∞) (r : ZMod m) : ℝ≥0∞ :=
  ∑ j : ZMod m, a j * b (r - j)

theorem coefficient_le_fold (m : ℕ) (a : ℤ → ℝ≥0∞) (n : ℤ) :
    a n ≤ foldLaurent m a (n : ZMod m) := by
  unfold foldLaurent
  simpa only [ite_true] using ENNReal.le_tsum (f := fun k : ℤ =>
    if (k : ZMod m) = (n : ZMod m) then a k else 0) n

private def convolutionReindex : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1 + p.2, p.1)
  invFun p := (p.2, p.1 - p.2)
  left_inv p := by simp
  right_inv p := by simp

private theorem tsum_split_by_residue {m : ℕ} [NeZero m] (f : ℤ → ℝ≥0∞) :
    (∑' i : ℤ, f i) = ∑ j : ZMod m, foldLaurent m f j := by
  rw [← ENNReal.tsum_fiberwise f (fun i : ℤ => (i : ZMod m)), tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [_root_.tsum_subtype]
  simp [foldLaurent, Set.indicator]

/-- Folding a Laurent product is exactly multiplication of the folded arrays
modulo the period. Nonnegative coefficients justify both changes of order. -/
theorem foldLaurent_convolution {m : ℕ} [NeZero m] (a b : ℤ → ℝ≥0∞) (r : ZMod m) :
    foldLaurent m (laurentConvolution a b) r =
      cyclicConvolution (foldLaurent m a) (foldLaurent m b) r := by
  let byOutput := fun p : ℤ × ℤ =>
    if (p.1 : ZMod m) = r then a p.2 * b (p.1 - p.2) else 0
  let byInput := fun p : ℤ × ℤ =>
    if ((p.1 + p.2 : ℤ) : ZMod m) = r then a p.1 * b p.2 else 0
  have slice (i : ℤ) :
      (∑' j : ℤ, byInput (i, j)) = a i * foldLaurent m b (r - (i : ZMod m)) := by
    rw [foldLaurent, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    have equivalent : ((i + j : ℤ) : ZMod m) = r ↔ (j : ZMod m) = r - (i : ZMod m) := by
      rw [Int.cast_add, add_comm, eq_sub_iff_add_eq]
    simp only [byInput, equivalent, mul_ite, mul_zero]
  have regroup (j : ZMod m) :
      foldLaurent m (fun i : ℤ => a i * foldLaurent m b (r - (i : ZMod m))) j =
        foldLaurent m a j * foldLaurent m b (r - j) := by
    rw [foldLaurent, foldLaurent, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun i => ?_
    split_ifs with same <;> simp [same]
  calc
    foldLaurent m (laurentConvolution a b) r =
        ∑' n : ℤ, ∑' i : ℤ, byOutput (n, i) := by
      refine tsum_congr fun n => ?_
      dsimp only [foldLaurent, laurentConvolution]
      by_cases eq : (n : ZMod m) = r <;> simp [byOutput, eq]
    _ = ∑' p : ℤ × ℤ, byOutput p := ENNReal.tsum_prod'.symm
    _ = ∑' p : ℤ × ℤ, byInput p := by
      rw [← convolutionReindex.tsum_eq byOutput]
      refine tsum_congr fun p => ?_
      simp [convolutionReindex, byOutput, byInput]
    _ = ∑' i : ℤ, a i * foldLaurent m b (r - (i : ZMod m)) := by
      rw [ENNReal.tsum_prod']
      exact tsum_congr slice
    _ = cyclicConvolution (foldLaurent m a) (foldLaurent m b) r := by
      rw [tsum_split_by_residue (m := m)]
      exact Finset.sum_congr rfl fun j _ => regroup j

theorem cyclicConvolution_mono {m : ℕ} [NeZero m] {a a' b b' : ZMod m → ℝ≥0∞}
    (aBound : ∀ j, a j ≤ a' j) (bBound : ∀ j, b j ≤ b' j) (r : ZMod m) :
    cyclicConvolution a b r ≤ cyclicConvolution a' b' r :=
  Finset.sum_le_sum fun j _ => mul_le_mul' (aBound j) (bBound (r - j))

/-- The terminal geometric weighting starts at frequency two. A period of m
therefore gives the m consecutive numerator terms for frequencies 2 to m+1. -/
theorem periodicTail_eq {m : ℕ} [NeZero m] (r : ℝ≥0∞) (array : ZMod m → ℝ≥0∞) :
    (∑' k : ℕ, r ^ (k + 2) * array (((k + 2 : ℕ) : ZMod m))) =
      (∑ j : Fin m, r ^ (j.val + 2) * array (((j.val + 2 : ℕ) : ZMod m))) / (1 - r ^ m) := by
  let e : (Fin m × ℕ) ≃ ℕ := (Equiv.prodComm (Fin m) ℕ).trans (Nat.divModEquiv m).symm
  have eachPoint (p : Fin m × ℕ) :
      r ^ (e p + 2) * array (((e p + 2 : ℕ) : ZMod m)) =
        (r ^ (p.1.val + 2) * array (((p.1.val + 2 : ℕ) : ZMod m))) * (r ^ m) ^ p.2 := by
    have residue : ((e p + 2 : ℕ) : ZMod m) = ((p.1.val + 2 : ℕ) : ZMod m) := by
      simp [e, Nat.divModEquiv_symm_apply, Nat.cast_add, Nat.cast_mul]
    have exponent : e p + 2 = p.1.val + 2 + m * p.2 := by
      change p.2 * m + p.1.val + 2 = p.1.val + 2 + m * p.2
      ring
    rw [residue, exponent, pow_add, pow_mul]
    ac_rfl
  calc
    _ = ∑' p : Fin m × ℕ, r ^ (e p + 2) * array (((e p + 2 : ℕ) : ZMod m)) :=
      (e.tsum_eq _).symm
    _ = ∑' p : Fin m × ℕ,
          (r ^ (p.1.val + 2) * array (((p.1.val + 2 : ℕ) : ZMod m))) * (r ^ m) ^ p.2 :=
      tsum_congr eachPoint
    _ = ∑' j : Fin m, ∑' k : ℕ,
          (r ^ (j.val + 2) * array (((j.val + 2 : ℕ) : ZMod m))) * (r ^ m) ^ k :=
      ENNReal.tsum_prod'
    _ = ∑' j : Fin m, (r ^ (j.val + 2) * array (((j.val + 2 : ℕ) : ZMod m))) * (1 - r ^ m)⁻¹ := by
      refine tsum_congr fun j => ?_
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = _ := by rw [tsum_fintype, div_eq_mul_inv, Finset.sum_mul]

/-- Terminal handoff of §6. The supplied nonnegative Laurent coefficient
majorant and its certified folded cap suffice to bound both quantities.
The folded cap itself is not manufactured by this argument. -/
theorem foldedBounds20 (coefficient : ℕ → ℝ≥0∞) (majorant : ℤ → ℝ≥0∞)
    (array : ZMod 20 → ℝ≥0∞) {r bound : ℝ≥0∞} (radius : r ≤ bound)
    (coefficientBound : ∀ n : ℕ, coefficient n ≤ majorant n)
    (foldedCap : ∀ j, foldLaurent 20 majorant j ≤ array j) :
    r * coefficient 1 ≤ bound * array 1 ∧
      (∑' k : ℕ, r ^ (k + 2) * coefficient (k + 2)) ≤
        (∑ j : Fin 20, bound ^ (j.val + 2) * array (((j.val + 2 : ℕ) : ZMod 20))) /
          (1 - bound ^ 20) := by
  have perMode (n : ℕ) : coefficient n ≤ array (n : ZMod 20) := by
    have inFiber : majorant (n : ℤ) ≤ foldLaurent 20 majorant (n : ZMod 20) := by
      simpa only [Int.cast_natCast] using coefficient_le_fold 20 majorant (n : ℤ)
    exact (coefficientBound n).trans (inFiber.trans (foldedCap (n : ZMod 20)))
  constructor
  · simpa only [Nat.cast_one] using mul_le_mul' radius (perMode 1)
  · refine (ENNReal.tsum_le_tsum fun k => mul_le_mul' (pow_le_pow_left' radius _) (perMode _)).trans_eq ?_
    exact periodicTail_eq bound array

/-! Fixed-point soundness of the cyclic arithmetic in the replay. -/

theorem le_upwardDiv_mul (numerator denominator : ℕ) (positive : 0 < denominator) :
    numerator ≤ upwardDiv numerator denominator * denominator := by
  by_cases exactDivision : numerator % denominator = 0
  · have decomposed := Nat.div_add_mod numerator denominator
    rw [exactDivision, add_zero] at decomposed
    simpa [upwardDiv, exactDivision, Nat.mul_comm] using decomposed.ge
  · calc
      numerator = denominator * (numerator / denominator) + numerator % denominator :=
        (Nat.div_add_mod _ _).symm
      _ ≤ denominator * (numerator / denominator) + denominator :=
        Nat.add_le_add_left (Nat.le_of_lt (Nat.mod_lt _ positive)) _
      _ = _ := by simp [upwardDiv, exactDivision, Nat.mul_add, Nat.mul_comm]

/-- View the scaled integer row in the finite part of the semiring used by
foldLaurent. All computational data remains natural numbers. -/
def decodeScaled (scale value : ℕ) : ℝ≥0 := (value : ℝ≥0) / (scale : ℝ≥0)

def decodeCyclic {m : ℕ} (scale : ℕ) (row : ZMod m → ℕ) (r : ZMod m) : ℝ≥0∞ :=
  (decodeScaled scale (row r) : ℝ≥0∞)

private theorem div_le_upwardDiv (numerator denominator : ℕ) (positive : 0 < denominator) :
    (numerator : ℝ≥0) / (denominator : ℝ≥0) ≤ (upwardDiv numerator denominator : ℝ≥0) :=
  (div_le_iff₀ (Nat.cast_pos.mpr positive)).2 (by
    exact_mod_cast le_upwardDiv_mul numerator denominator positive)

/-- Round a single entry after dividing it. Used for each logarithm term W/k. -/
theorem decodeScaled_div_le_upwardDiv (scale numerator divisor : ℕ) (positive : 0 < divisor) :
    decodeScaled scale numerator / (divisor : ℝ≥0) ≤
      decodeScaled scale (upwardDiv numerator divisor) := by
  unfold decodeScaled
  rw [div_div, mul_comm (scale : ℝ≥0), ← div_div]
  exact div_le_div_of_nonneg_right (div_le_upwardDiv numerator divisor positive) zero_le

/-- Soundness of the rounded cyclic multiplication: decoding its output
upper bounds the exact cyclic convolution of decoded inputs, divided by d. -/
theorem roundedCyclicDiv_sound {m : ℕ} [NeZero m] {scale divisor : ℕ}
    (scalePos : 0 < scale) (divisorPos : 0 < divisor)
    (a b : ZMod m → ℕ) (r : ZMod m) :
    cyclicConvolution (decodeCyclic scale a) (decodeCyclic scale b) r / (divisor : ℝ≥0∞) ≤
      decodeCyclic scale (roundedCyclicDiv scale divisor a b) r := by
  let numerator := ∑ j : ZMod m, a j * b (r - j)
  have arithmetic :
      (∑ j : ZMod m, decodeScaled scale (a j) * decodeScaled scale (b (r - j))) /
          (divisor : ℝ≥0) =
        ((numerator : ℝ≥0) / ((scale * divisor : ℕ) : ℝ≥0)) / (scale : ℝ≥0) := by
    unfold decodeScaled
    simp_rw [div_mul_div_comm]
    rw [← Finset.sum_div, div_div, div_div]
    simp only [Nat.cast_mul, Nat.cast_sum, numerator]
    ring
  have realBound :
      (∑ j : ZMod m, decodeScaled scale (a j) * decodeScaled scale (b (r - j))) /
          (divisor : ℝ≥0) ≤ decodeScaled scale (roundedCyclicDiv scale divisor a b r) := by
    rw [arithmetic]
    unfold decodeScaled roundedCyclicDiv
    exact div_le_div_of_nonneg_right (div_le_upwardDiv numerator (scale * divisor)
      (Nat.mul_pos scalePos divisorPos)) zero_le
  have divisorNonzero : (divisor : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr divisorPos.ne'
  simpa only [cyclicConvolution, decodeCyclic, ENNReal.coe_div divisorNonzero,
    ENNReal.ofNNReal_finsetSum, ENNReal.coe_mul, ENNReal.coe_natCast] using
    (ENNReal.coe_le_coe.mpr realBound)

/-- Exact cyclic powers, allowing the step k+1 to be divided by d(k+1).
Taking every divisor to be one gives Q^k; taking d(k)=k gives P^k/k!. -/
def dividedCyclicPower {m : ℕ} [NeZero m] (a : ZMod m → ℝ≥0∞) (d : ℕ → ℕ) :
    ℕ → ZMod m → ℝ≥0∞
  | 0 => fun r => if r = 0 then 1 else 0
  | k + 1 => fun r => cyclicConvolution (dividedCyclicPower a d k) a r / (d (k + 1) : ℝ≥0∞)

/-- Each rounded row majorizes the corresponding exact recurrence whenever
the decoded base row does. Upward rounding is preserved at every step. -/
theorem roundedCyclicPower_sound {m : ℕ} [NeZero m] {scale : ℕ} (scalePos : 0 < scale)
    (d : ℕ → ℕ) (positiveDivisor : ∀ k, 0 < d (k + 1))
    (a : ZMod m → ℝ≥0∞) (row : ZMod m → ℕ) (dominates : ∀ j, a j ≤ decodeCyclic scale row j)
    (k : ℕ) (r : ZMod m) :
    dividedCyclicPower a d k r ≤ decodeCyclic scale (roundedCyclicPower scale row d k) r := by
  induction k generalizing r with
  | zero =>
    simp only [dividedCyclicPower, roundedCyclicPower, decodeCyclic, decodeScaled]
    by_cases zero : r = 0
    · simp [zero, div_self (Nat.cast_ne_zero.mpr scalePos.ne' : (scale : ℝ≥0) ≠ 0)]
    · simp [zero]
  | succ k ih =>
    rw [dividedCyclicPower, roundedCyclicPower]
    exact (ENNReal.div_le_div_right (cyclicConvolution_mono ih dominates r) _).trans
      (roundedCyclicDiv_sound scalePos (positiveDivisor k) _ _ r)

/-- Endpoints, in thousandths, of the shift cell indexed from zero. -/
def shiftLower (k : ℕ) : ℤ := -323 + 10 * (k : ℤ)

def shiftUpper (k : ℕ) : ℤ := min 323 (shiftLower k + 10)

/-- The 65 cells used in the replay cover every real admissible shift,
including both global endpoints and the shorter final cell. -/
theorem shiftCells_cover {c : ℝ} (lower : (-323 : ℝ) / 1000 ≤ c)
    (upper : c ≤ 323 / 1000) :
    ∃ k < 65, ((shiftLower k : ℤ) : ℝ) / 1000 ≤ c ∧
      c ≤ ((shiftUpper k : ℤ) : ℝ) / 1000 := by
  let s := (1000 * c + 323) / 10
  have sNonneg : 0 ≤ s := by dsimp [s]; linarith
  have sSmall : s < 65 := by dsimp [s]; linarith
  let k := ⌊s⌋₊
  have floorLe : (k : ℝ) ≤ s := Nat.floor_le sNonneg
  have ltSucc : s < (k : ℝ) + 1 := Nat.lt_floor_add_one s
  have index : k < 65 := by exact_mod_cast floorLe.trans_lt sSmall
  refine ⟨k, index, ?_, ?_⟩
  · have linear : ((shiftLower k : ℤ) : ℝ) = -323 + 10 * (k : ℝ) := by
      simp [shiftLower]
    rw [linear]
    dsimp [s] at floorLe
    linarith
  · have linear : ((shiftUpper k : ℤ) : ℝ) =
        min 323 (-323 + 10 * (k : ℝ) + 10) := by
      simp [shiftUpper, shiftLower]
    rw [linear, le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)]
    apply le_min
    · linarith
    · dsimp [s] at ltSucc
      linarith

end

/-! ## Exact arithmetic executable replay of the 65 cells -/

def majorantScale : ℕ := 10 ^ 36

def majorantRatio : ℚ := 161 / 1000

def majorantPCap : ℚ := 27 / 100
def majorantQCap : ℚ := 32 / 100

def scaledCeil (value : ℚ) : ℕ := ((majorantScale : ℚ) * value).ceil.toNat

private theorem listSum_range_eq_finset {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

def expUpperRational (x : ℚ) : ℚ :=
  ((List.range 36).map fun j => x ^ j / (j.factorial : ℚ)).sum +
    2 * |x| ^ 36 / ((36 : ℕ).factorial : ℚ)

/-! Real soundness of the rational exponential allowance used by the replay. -/

/-- The rational Taylor polynomial plus its factorial error bounds the
real exponential on the entire range of arguments used by the replay. -/
theorem expUpperRational_sound {x : ℚ} (bounded : |x| ≤ 4) :
    Real.exp (x : ℝ) ≤ (expUpperRational x : ℝ) := by
  let realX : ℝ := x
  let polynomial : ℝ := ∑ j ∈ Finset.range 36, realX ^ j / (j.factorial : ℝ)
  have realBound : |realX| ≤ 4 := by
    change |(x : ℝ)| ≤ _
    exact_mod_cast bounded
  have taylorInput : ‖(realX : ℂ)‖ / ((36 : ℕ).succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
    linarith
  have taylor := Complex.exp_bound' (x := (realX : ℂ)) (n := 36) taylorInput
  have polynomialCast : (polynomial : ℂ) =
      ∑ j ∈ Finset.range 36, (realX : ℂ) ^ j / (j.factorial : ℂ) := by
    change Complex.ofRealHom (∑ j ∈ Finset.range 36, realX ^ j / (j.factorial : ℝ)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((realX ^ j / (j.factorial : ℝ) : ℝ) : ℂ) = _
    push_cast
    rfl
  rw [← polynomialCast, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at taylor
  simp only [Complex.norm_real, Real.norm_eq_abs] at taylor
  have upperCast : (expUpperRational x : ℝ) =
      polynomial + 2 * |realX| ^ 36 / ((36 : ℕ).factorial : ℝ) := by
    unfold expUpperRational polynomial realX
    rw [listSum_range_eq_finset]
    push_cast
    ring
  have upperDifference := (le_abs_self (Real.exp realX - polynomial)).trans taylor
  rw [upperCast]
  change Real.exp realX ≤ _
  calc
    _ ≤ polynomial + |realX| ^ 36 / ((36 : ℕ).factorial : ℝ) * 2 :=
      sub_le_iff_le_add'.mp upperDifference
    _ = _ := by ring

/-- Conversion to scale 10^36 does not round a nonnegative rational cap
downward. -/
theorem le_scaledCeil_decode {x : ℚ} (nonneg : 0 ≤ x) :
    (x : ℝ) ≤ (scaledCeil x : ℝ) / (majorantScale : ℝ) := by
  apply (le_div_iff₀ (by norm_num [majorantScale])).mpr
  let product := (majorantScale : ℚ) * x
  have upper : product ≤ (product.ceil : ℚ) := Rat.le_ceil
  have productNonneg : 0 ≤ product := mul_nonneg (by positivity) nonneg
  have ceilNonneg : 0 ≤ product.ceil := by exact_mod_cast productNonneg.trans upper
  have castUpper : (product : ℝ) ≤ ((product.ceil : ℤ) : ℝ) := by exact_mod_cast upper
  unfold scaledCeil
  change (x : ℝ) * (majorantScale : ℝ) ≤ (product.ceil.toNat : ℝ)
  have agree : (product.ceil.toNat : ℝ) = ((product.ceil : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg ceilNonneg
  rw [agree]
  simpa only [product, Rat.cast_mul, Rat.cast_natCast, mul_comm] using castUpper

abbrev PackedMajorantRow := Vector ℕ 20

def packedSlot (row : PackedMajorantRow) (j : Fin 20) : ℕ :=
  row[j.val]'j.isLt

/-- Pack the exact rounded operation eagerly, so reusing a power does not
recursively recompute all its entries. Use concrete `Fin` arithmetic for the
evaluator and the residue-ring interface for the proof. -/
def packedRoundedCyclicDiv (divisor : ℕ) (a b : PackedMajorantRow) : PackedMajorantRow :=
  Vector.ofFn fun r : Fin 20 =>
    upwardDiv ((List.finRange 20).map fun j => packedSlot a j * packedSlot b (r - j)).sum
      (majorantScale * divisor)

theorem packedRoundedCyclicDiv_slot (divisor : ℕ) (a b : PackedMajorantRow) (r : ZMod 20) :
    packedSlot (packedRoundedCyclicDiv divisor a b) r =
      roundedCyclicDiv (m := 20) majorantScale divisor (packedSlot a) (packedSlot b) r := by
  let rr : Fin 20 := r
  let term (j : Fin 20) := packedSlot a j * packedSlot b (rr - j)
  have sumEq := List.sum_toFinset term (List.nodup_finRange 20)
  rw [List.toFinset_finRange] at sumEq
  simp only [packedSlot, packedRoundedCyclicDiv, Vector.getElem_ofFn, roundedCyclicDiv]
  change upwardDiv ((List.finRange 20).map term).sum _ =
    upwardDiv (∑ j : Fin 20, term j) _
  rw [sumEq]

def incrementSlot (row : PackedMajorantRow) (index : ℤ) (increment : ℕ) : PackedMajorantRow :=
  Vector.ofFn fun j : Fin 20 =>
    row[j.val]'j.isLt + if j.val = (index % 20).toNat then increment else 0

def rowMass (row : PackedMajorantRow) : ℕ := row.toArray.foldl (· + ·) 0

/-- Upper bounds for |h_j| in millionths from the manuscript's table (10).
The proof that the table bounds the actual coefficients is not rerun here. -/
def coefficientMillionths (t : ℕ) (negative : Bool) (j : ℕ) : ℕ :=
  let values :=
    if t = 1 then
      if negative then #[123000, 43000, 3000, 300, 100, 30, 10, 10, 10, 10]
      else #[752000, 163000, 11000, 2500, 200, 40, 10, 10, 10, 10]
    else
      if negative then #[28000, 15000, 4000, 300, 100, 30, 10, 10, 10, 10]
      else #[2189000, 267000, 34000, 4000, 500, 60, 10, 10, 10, 10]
  values.getD (j - 1) 0

def initialMajorantRows (t : ℕ) (lower upper : ℤ) :
    PackedMajorantRow × PackedMajorantRow × PackedMajorantRow := Id.run do
  let r := majorantRatio
  let tail := 4 * r ^ 17 * (19 - 18 * r) / (1 - r) ^ 2
  let initial : PackedMajorantRow := Vector.replicate 20 (scaledCeil tail)
  let mut P := initial
  let mut Q := initial
  let mut D := initial
  for n in [1:17] do
    for negative in [false, true] do
      let index : ℤ := if negative then -(n : ℤ) else (n : ℤ)
      let a := if negative then 323 + upper else 323 - lower
      let b := if negative then 323 - lower else 323 + upper
      let bound := 2 * ((a : ℚ) + (b : ℚ) * r ^ (2 * n)) * r ^ n /
        (1000 * (1 - r ^ (4 * n)))
      P := incrementSlot P index (scaledCeil bound)
      Q := incrementSlot Q index (scaledCeil ((n : ℚ) * bound))
      D := incrementSlot D index (scaledCeil (((index - (t : ℤ)).natAbs : ℚ) * bound))
  return (P, Q, D)

/-- The arithmetic of one of the source's cells, with the same conservative
per-residue charges and the same final geometric extraction. -/
def replayMajorantCell (t k : ℕ) : Except String (ℚ × ℚ) := do
  if (t ≠ 1 ∧ t ≠ 2) ∨ k ≥ 65 then throw "invalid case or shift cell"
  let lower := shiftLower k
  let upper := shiftUpper k
  let r := majorantRatio
  let p := majorantPCap
  let q := majorantQCap
  let (P, Q, D₀) := initialMajorantRows t lower upper
  if ¬ ((rowMass P : ℚ) < (majorantScale : ℚ) * p ∧
      (rowMass Q : ℚ) < (majorantScale : ℚ) * q) then throw "initial coefficient mass exceeds cap"
  let mut D := D₀
  let mut W := Q
  for power in [2:33] do
    W := packedRoundedCyclicDiv 1 W Q
    D := Vector.ofFn fun j => packedSlot D j + upwardDiv (packedSlot W j) power
  let identity : PackedMajorantRow := Vector.ofFn fun j => if j.val = 0 then majorantScale else 0
  let mut V : Array PackedMajorantRow := #[identity]
  for power in [1:33] do
    V := V.push (packedRoundedCyclicDiv power (V.getD (power - 1) identity) P)
  for j in [1:11] do
    let E : PackedMajorantRow := Vector.ofFn fun n =>
      ((List.range 33).map fun power => packedSlot (V.getD power identity) n * j ^ power).sum
    let remainder := scaledCeil (2 * ((j : ℚ) * p) ^ 33 / ((33 : ℕ).factorial : ℚ))
    for negative in [false, true] do
      let h := coefficientMillionths t negative j
      let shift : ℤ := if negative then -(j : ℤ) else j
      let endpoint := if negative then -lower else upper
      let expArgument := (j : ℚ) * (endpoint : ℚ) / 1000
      if |expArgument| > 4 then throw "exponential argument outside certified interval"
      let factor := scaledCeil (expUpperRational expArgument)
      D := Vector.ofFn fun n =>
        let source := Fin.ofNat 20 (((n.val : ℤ) - shift) % 20).toNat
        packedSlot D n +
          upwardDiv (h * factor * (packedSlot E source + remainder)) (majorantScale * 10 ^ 6)
  let b := (scaledCeil (expUpperRational (593 / 1000)) : ℚ) / (6 * (majorantScale : ℚ))
  if ¬ b < 1 then throw "outer exponential series is not geometric"
  let totalRemainder := q ^ 33 / (1 - q) + 6000 * b ^ 11 / (11 * (1 - b))
  D := Vector.ofFn fun j => packedSlot D j + scaledCeil totalRemainder
  let first := r * (packedSlot D 1 : ℚ) / (majorantScale : ℚ)
  let tail := ((List.range 20).map fun j => r ^ (j + 2) * (packedSlot D (Fin.ofNat 20 (j + 2)) : ℚ)).sum /
    ((majorantScale : ℚ) * (1 - r ^ 20))
  return (first, tail)

def certifyMajorantCase (t : ℕ) : Except String (ℕ × ℕ) := do
  let mut first : ℚ := 0
  let mut tail : ℚ := 0
  for k in [0:65] do
    let (a, b) ← replayMajorantCell t k
    first := max first a
    tail := max tail b
  let firstTarget : ℚ := if t = 1 then 21 / 100 else 54 / 100
  if ¬ (first < firstTarget ∧ tail < 25 / 1000) then throw "terminal cap failed"
  return (((10 ^ 6 : ℚ) * first).ceil.toNat, ((10 ^ 6 : ℚ) * tail).ceil.toNat)

def majorantReplay : Except String ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let first ← certifyMajorantCase 1
  let second ← certifyMajorantCase 2
  return (first, second)


end KiwiLean.R400

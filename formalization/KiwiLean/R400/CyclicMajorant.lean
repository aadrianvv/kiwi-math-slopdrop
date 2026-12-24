module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.List.GetD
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
    (coefficientBound : ∀ n : ℕ, 0 < n → coefficient n ≤ majorant n)
    (foldedCap : ∀ j, foldLaurent 20 majorant j ≤ array j) :
    r * coefficient 1 ≤ bound * array 1 ∧
      (∑' k : ℕ, r ^ (k + 2) * coefficient (k + 2)) ≤
        (∑ j : Fin 20, bound ^ (j.val + 2) * array (((j.val + 2 : ℕ) : ZMod 20))) /
          (1 - bound ^ 20) := by
  have perMode (n : ℕ) (positive : 0 < n) : coefficient n ≤ array (n : ZMod 20) := by
    have inFiber : majorant (n : ℤ) ≤ foldLaurent 20 majorant (n : ZMod 20) := by
      simpa only [Int.cast_natCast] using coefficient_le_fold 20 majorant (n : ℤ)
    exact (coefficientBound n positive).trans (inFiber.trans (foldedCap (n : ZMod 20)))
  constructor
  · simpa only [Nat.cast_one] using mul_le_mul' radius (perMode 1 (by decide))
  · refine (ENNReal.tsum_le_tsum fun k => mul_le_mul' (pow_le_pow_left' radius _) (perMode _ (by omega))).trans_eq ?_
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

def rowMass (row : PackedMajorantRow) : ℕ := ((List.finRange 20).map (packedSlot row)).sum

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

/-- Nonzero signed frequency; false is the positive term. -/
def harmonicIndex (n : ℕ) (negative : Bool) : ℤ :=
  if negative then -(n : ℤ) else n

def slotOfIndex (j : ℤ) : Fin 20 :=
  Fin.ofNat 20 (j % 20).toNat

/-- Rational bound from (5) for one nonzero mode in a shift cell. -/
def initialCoefficientCap (lower upper : ℤ) (n : ℕ) (negative : Bool) : ℚ :=
  let r := majorantRatio
  let a := if negative then 323 + upper else 323 - lower
  let b := if negative then 323 - lower else 323 + upper
  2 * ((a : ℚ) + (b : ℚ) * r ^ (2 * n)) * r ^ n /
    (1000 * (1 - r ^ (4 * n)))

/-- Common bound charged to every residue for the omitted modes `|n|≥17`. -/
def initialTail : ℚ :=
  4 * majorantRatio ^ 17 * (19 - 18 * majorantRatio) / (1 - majorantRatio) ^ 2

def initialSlotCharge (caps : ℕ → Bool → ℚ) (n : ℕ) (negative : Bool) (out : Fin 20) : ℕ :=
  if slotOfIndex (harmonicIndex n negative) = out then scaledCeil (caps n negative) else 0

def initialMajorantRow (caps : ℕ → Bool → ℚ) : PackedMajorantRow :=
  Vector.ofFn fun out => scaledCeil initialTail + ((List.range 16).map fun i =>
    initialSlotCharge caps (i + 1) false out + initialSlotCharge caps (i + 1) true out).sum

def initialMajorantRows (t : ℕ) (lower upper : ℤ) :
    PackedMajorantRow × PackedMajorantRow × PackedMajorantRow :=
  let coeff := initialCoefficientCap lower upper
  (initialMajorantRow coeff,
    initialMajorantRow (fun n negative => (n : ℚ) * coeff n negative),
    initialMajorantRow (fun n negative => (((harmonicIndex n negative - (t : ℤ)).natAbs : ℕ) : ℚ) *
      coeff n negative))

/-- Exactly the rational readout used in each cell: its 20 numerator terms
are modes 2 through 21, followed by the common geometric denominator. -/
def majorantReadout (D : PackedMajorantRow) : ℚ × ℚ :=
  let r := majorantRatio
  let first := r * (packedSlot D 1 : ℚ) / (majorantScale : ℚ)
  let tail := ((List.range 20).map fun j =>
    r ^ (j + 2) * (packedSlot D (Fin.ofNat 20 (j + 2)) : ℚ)).sum /
    ((majorantScale : ℚ) * (1 - r ^ 20))
  (first, tail)

private theorem decodePacked_eq_ofReal (D : PackedMajorantRow) (j : ZMod 20) :
    decodeCyclic (m := 20) majorantScale (packedSlot D) j =
      ENNReal.ofReal (((packedSlot D j : ℚ) / (majorantScale : ℚ) : ℚ) : ℝ) := by
  unfold decodeCyclic
  rw [ENNReal.coe_nnreal_eq]
  congr 1
  simp only [decodeScaled, NNReal.coe_div, NNReal.coe_natCast, Rat.cast_div, Rat.cast_natCast]

private theorem majorantReadout_fst (D : PackedMajorantRow) :
    ENNReal.ofReal ((majorantReadout D).1 : ℝ) =
      ENNReal.ofReal (majorantRatio : ℝ) *
        decodeCyclic (m := 20) majorantScale (packedSlot D) 1 := by
  rw [decodePacked_eq_ofReal]
  simp only [majorantReadout, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
    mul_div_assoc, ENNReal.ofReal_mul (by norm_num [majorantRatio] : 0 ≤ (majorantRatio : ℝ))]
  rfl

private theorem majorantReadout_snd (D : PackedMajorantRow) :
    ENNReal.ofReal ((majorantReadout D).2 : ℝ) =
      (∑ j : Fin 20, ENNReal.ofReal (majorantRatio : ℝ) ^ (j.val + 2) *
        decodeCyclic (m := 20) majorantScale (packedSlot D) (((j.val + 2 : ℕ) : ZMod 20))) /
        (1 - ENNReal.ofReal (majorantRatio : ℝ) ^ 20) := by
  let r : ℝ := majorantRatio
  have rNonneg : 0 ≤ r := by norm_num [r, majorantRatio]
  have geomPos : 0 < 1 - r ^ 20 := by norm_num [r, majorantRatio]
  have rationalCast : ((majorantReadout D).2 : ℝ) =
      (∑ j : Fin 20, r ^ (j.val + 2) *
        ((packedSlot D (Fin.ofNat 20 (j.val + 2)) : ℝ) / (majorantScale : ℝ))) /
        (1 - r ^ 20) := by
    simp only [majorantReadout, listSum_range_eq_finset, Rat.cast_div, Rat.cast_sum,
      Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast]
    rw [Finset.sum_range, ← div_div, Finset.sum_div]
    simp only [mul_div_assoc, r]
  rw [rationalCast, ENNReal.ofReal_div_of_pos geomPos, ENNReal.ofReal_sub 1 (pow_nonneg rNonneg _),
    ENNReal.ofReal_one, ENNReal.ofReal_pow rNonneg]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_mul (pow_nonneg rNonneg _), ENNReal.ofReal_pow rNonneg, decodePacked_eq_ofReal]
  simp only [Rat.cast_div, Rat.cast_natCast]
  rfl

/-- A proof that the final evaluated row dominates the entire folded
majorant can be consumed directly by the exact rational readout. The folded
cap is a premise, not a consequence of executing the arithmetic. -/
theorem majorantReadout_sound (D : PackedMajorantRow) (coefficient : ℕ → ℝ≥0∞)
    (majorant : ℤ → ℝ≥0∞) {rho : ℝ≥0∞}
    (radius : rho ≤ ENNReal.ofReal (majorantRatio : ℝ))
    (coefficientBound : ∀ n : ℕ, 0 < n → coefficient n ≤ majorant n)
    (foldedCap : ∀ j, foldLaurent 20 majorant j ≤
      decodeCyclic (m := 20) majorantScale (packedSlot D) j) :
    rho * coefficient 1 ≤ ENNReal.ofReal ((majorantReadout D).1 : ℝ) ∧
      (∑' k : ℕ, rho ^ (k + 2) * coefficient (k + 2)) ≤
        ENNReal.ofReal ((majorantReadout D).2 : ℝ) := by
  rw [majorantReadout_fst, majorantReadout_snd]
  exact foldedBounds20 coefficient majorant _ radius coefficientBound foldedCap

def packedIdentity : PackedMajorantRow :=
  Vector.ofFn fun r => if r = 0 then majorantScale else 0

def packedPower (row : PackedMajorantRow) (divisor : ℕ → ℕ) :
    ℕ → PackedMajorantRow
  | 0 => packedIdentity
  | k + 1 => packedRoundedCyclicDiv (divisor (k + 1)) (packedPower row divisor k) row

/-- Cache the 33 relevant power rows, keeping the divided power visible in
the statement of the finite comparison. -/
def packedPowersUpTo (row : PackedMajorantRow) (divisor : ℕ → ℕ) :
    ℕ → List PackedMajorantRow
  | 0 => [packedIdentity]
  | k + 1 =>
    let previous := packedPowersUpTo row divisor k
    previous ++ [packedRoundedCyclicDiv (divisor (k + 1)) (previous.getLastD packedIdentity) row]

private theorem packedPowersUpTo_last (row : PackedMajorantRow) (divisor : ℕ → ℕ) (k : ℕ) :
    (packedPowersUpTo row divisor k).getLastD packedIdentity = packedPower row divisor k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [packedPowersUpTo]
    have last (l : List PackedMajorantRow) (x : PackedMajorantRow) :
        (l ++ [x]).getLastD packedIdentity = x := by simp
    rw [last, ih]
    rfl

private theorem packedPowersUpTo_eq (row : PackedMajorantRow) (divisor : ℕ → ℕ) (k : ℕ) :
    packedPowersUpTo row divisor k = (List.range (k + 1)).map (packedPower row divisor) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [packedPowersUpTo, packedPowersUpTo_last, ih, List.range_succ (n := k + 1), List.map_append]
    rfl

private theorem packedPowersUpTo_at32 (row : PackedMajorantRow) (divisor : ℕ → ℕ)
    (k : ℕ) (within : k < 33) :
    (packedPowersUpTo row divisor 32).getD k packedIdentity = packedPower row divisor k := by
  rw [packedPowersUpTo_eq]
  have inRange : k < ((List.range 33).map (packedPower row divisor)).length := by simpa using within
  rw [List.getD_eq_getElem _ _ inRange]
  simp

def shiftedSlotIndex (n : Fin 20) (shift : ℤ) : Fin 20 :=
  Fin.ofNat 20 (((n.val : ℤ) - shift) % 20).toNat

def expArgument (lower upper : ℤ) (n : ℕ) (negative : Bool) : ℚ :=
  (n : ℚ) * ((if negative then -lower else upper : ℤ) : ℚ) / 1000

def logPowerSum (qPowers : List PackedMajorantRow) (r : Fin 20) : ℕ :=
  ((List.range 31).map fun i =>
    upwardDiv (packedSlot (qPowers.getD (i + 2) packedIdentity) r) (i + 2)).sum

def expPowerSum (pPowers : List PackedMajorantRow) (n : ℕ) (r : Fin 20) : ℕ :=
  ((List.range 33).map fun i =>
    packedSlot (pPowers.getD i packedIdentity) r * n ^ i).sum

def expPowerRemainder (n : ℕ) : ℚ :=
  2 * ((n : ℚ) * majorantPCap) ^ 33 / ((33 : ℕ).factorial : ℚ)

def scaledHarmonicCharge (h factor expansion : ℕ) : ℕ :=
  upwardDiv (h * factor * expansion) (majorantScale * 10 ^ 6)

def numericHarmonicRow (pPowers : List PackedMajorantRow) (t : ℕ) (lower upper : ℤ)
    (n : ℕ) (negative : Bool) : PackedMajorantRow :=
  let h := coefficientMillionths t negative n
  let factor := scaledCeil (expUpperRational (expArgument lower upper n negative))
  let remainder := scaledCeil (expPowerRemainder n)
  Vector.ofFn fun r =>
    let source := shiftedSlotIndex r (harmonicIndex n negative)
    scaledHarmonicCharge h factor (expPowerSum pPowers n source + remainder)

def numericHarmonicCharge (pPowers : List PackedMajorantRow) (t : ℕ) (lower upper : ℤ)
    (n : ℕ) (negative : Bool) (r : Fin 20) : ℕ :=
  packedSlot (numericHarmonicRow pPowers t lower upper n negative) r

def outerGeometricRatio : ℚ :=
  (scaledCeil (expUpperRational (593 / 1000)) : ℚ) / (6 * (majorantScale : ℚ))

def logSeriesRemainder : ℚ :=
  majorantQCap ^ 33 / (1 - majorantQCap)

def outerSeriesRemainder : ℚ :=
  6000 * outerGeometricRatio ^ 11 / (11 * (1 - outerGeometricRatio))

/-- The actual final integer row of the §6 calculation. Each row is built
from the same cached powers and upward charges used in the replay. -/
def assembleMajorantRow (t : ℕ) (lower upper : ℤ) (P Q D₀ : PackedMajorantRow) :
    PackedMajorantRow :=
  let qPowers := packedPowersUpTo Q (fun _ => 1) 32
  let pPowers := packedPowersUpTo P id 32
  let harmonics := (List.range 10).map fun i =>
    (numericHarmonicRow pPowers t lower upper (i + 1) false,
      numericHarmonicRow pPowers t lower upper (i + 1) true)
  let remainder := scaledCeil (logSeriesRemainder + outerSeriesRemainder)
  Vector.ofFn fun r => packedSlot D₀ r + logPowerSum qPowers r +
    (harmonics.map fun rows => packedSlot rows.1 r + packedSlot rows.2 r).sum + remainder

def expArgumentsInRange (lower upper : ℤ) : Bool :=
  (List.range 10).all (fun i => decide (|expArgument lower upper (i + 1) false| ≤ 4 ∧
    |expArgument lower upper (i + 1) true| ≤ 4))

def guardedMajorantRow (t k : ℕ) (lower upper : ℤ) (P Q D₀ : PackedMajorantRow) :
    Except String PackedMajorantRow :=
  if (t ≠ 1 ∧ t ≠ 2) ∨ k ≥ 65 then .error "invalid case or shift cell"
  else if ¬ ((rowMass P : ℚ) < (majorantScale : ℚ) * majorantPCap ∧
      (rowMass Q : ℚ) < (majorantScale : ℚ) * majorantQCap) then
    .error "initial coefficient mass exceeds cap"
  else if !expArgumentsInRange lower upper then .error "exponential argument outside certified interval"
  else if ¬ outerGeometricRatio < 1 then .error "outer exponential series is not geometric"
  else .ok (assembleMajorantRow t lower upper P Q D₀)

def replayMajorantCellRow (t k : ℕ) : Except String PackedMajorantRow :=
  let lower := shiftLower k
  let upper := shiftUpper k
  let (P, Q, D₀) := initialMajorantRows t lower upper
  guardedMajorantRow t k lower upper P Q D₀

/-- Replay the source cell and apply the exact rational geometric readout. -/
def replayMajorantCell (t k : ℕ) : Except String (ℚ × ℚ) := do
  return majorantReadout (← replayMajorantCellRow t k)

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


/-! ### Connect the executable assembly to the folded coefficient estimates. -/

noncomputable section

def decodeEntry (v : ℕ) : ℝ≥0∞ :=
  (decodeScaled majorantScale v : ℝ≥0∞)

def boundRat (x : ℚ) : ℝ≥0∞ := ENNReal.ofReal (x : ℝ)

private theorem decodeEntry_add (a b : ℕ) :
    decodeEntry (a + b) = decodeEntry a + decodeEntry b := by
  simp only [decodeEntry, ← ENNReal.coe_add, decodeScaled, Nat.cast_add, add_div]

private theorem decodeEntry_sum {α : Type*} (I : Finset α) (f : α → ℕ) :
    decodeEntry (∑ i ∈ I, f i) = ∑ i ∈ I, decodeEntry (f i) := by
  simp only [decodeEntry, decodeScaled, Nat.cast_sum, ← ENNReal.ofNNReal_finsetSum, Finset.sum_div]

private theorem decodeEntry_mul (a b : ℕ) :
    decodeEntry (a * b) = (a : ℝ≥0∞) * decodeEntry b := by
  simp only [decodeEntry, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
    decodeScaled, Nat.cast_mul, mul_div_assoc]

private theorem decodeEntry_div (a d : ℕ) (positive : 0 < d) :
    decodeEntry a / (d : ℝ≥0∞) ≤ decodeEntry (upwardDiv a d) := by
  have nonzero : (d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  simpa only [decodeEntry, ENNReal.coe_div nonzero, ENNReal.coe_natCast] using
    ENNReal.coe_le_coe.mpr (decodeScaled_div_le_upwardDiv majorantScale a d positive)

private theorem boundRat_add {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    boundRat (x + y) = boundRat x + boundRat y := by
  unfold boundRat
  rw [Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast hx) (by exact_mod_cast hy)]

private theorem ceilEntry (x : ℚ) (hx : 0 ≤ x) : boundRat x ≤ decodeEntry (scaledCeil x) := by
  unfold boundRat decodeEntry
  rw [ENNReal.coe_nnreal_eq]
  exact ENNReal.ofReal_le_ofReal (by
    simp only [decodeScaled, NNReal.coe_div, NNReal.coe_natCast]
    exact le_scaledCeil_decode hx)

private theorem packedPower_slot (P : PackedMajorantRow) (d : ℕ → ℕ) (k : ℕ) (r : ZMod 20) :
    packedSlot (packedPower P d k) r =
      roundedCyclicPower (m := 20) majorantScale (packedSlot P) d k r := by
  induction k generalizing r with
  | zero =>
    simp only [packedPower, packedIdentity, packedSlot, Vector.getElem_ofFn, roundedCyclicPower]
    cases r
    rfl
  | succ k ih =>
    rw [packedPower, packedRoundedCyclicDiv_slot]
    change roundedCyclicDiv (m := 20) _ _ _ _ _ =
      roundedCyclicDiv (m := 20) _ _ _ _ _
    congr 1
    exact funext ih

private theorem packedPower_dom (P : PackedMajorantRow) (a : ZMod 20 → ℝ≥0∞)
    (bounds : ∀ r, a r ≤ decodeEntry (packedSlot P r)) (d : ℕ → ℕ)
    (positive : ∀ k, 0 < d (k + 1)) (k : ℕ) (r : ZMod 20) :
    dividedCyclicPower a d k r ≤ decodeEntry (packedSlot (packedPower P d k) r) := by
  rw [packedPower_slot]
  exact roundedCyclicPower_sound (m := 20) (by norm_num [majorantScale])
    d positive a (packedSlot P) bounds k r

def exactLogTerm (Q : ZMod 20 → ℝ≥0∞) (k : ℕ) (r : ZMod 20) : ℝ≥0∞ :=
  dividedCyclicPower Q (fun _ => 1) k r / (k : ℝ≥0∞)

def exactExpTerm (P : ZMod 20 → ℝ≥0∞) (n k : ℕ) (r : ZMod 20) : ℝ≥0∞ :=
  (n : ℝ≥0∞) ^ k * dividedCyclicPower P id k r

private theorem logPowerSum_dom (Q : PackedMajorantRow) (exactQ : ZMod 20 → ℝ≥0∞)
    (bounds : ∀ r, exactQ r ≤ decodeEntry (packedSlot Q r)) (r : ZMod 20) :
    (∑ i ∈ Finset.range 31, exactLogTerm exactQ (i + 2) r) ≤
      decodeEntry (logPowerSum (packedPowersUpTo Q (fun _ => 1) 32) r) := by
  unfold logPowerSum
  rw [listSum_range_eq_finset, decodeEntry_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [packedPowersUpTo_at32 _ _ _ (by have := Finset.mem_range.mp hi; omega)]
  exact (ENNReal.div_le_div_right (packedPower_dom Q exactQ bounds (fun _ => 1)
      (by simp) (i + 2) r) _).trans (decodeEntry_div _ _ (by omega))

private theorem expPowerSum_dom (P : PackedMajorantRow) (exactP : ZMod 20 → ℝ≥0∞)
    (bounds : ∀ r, exactP r ≤ decodeEntry (packedSlot P r)) (n : ℕ) (r : ZMod 20) :
    (∑ i ∈ Finset.range 33, exactExpTerm exactP n i r) ≤
      decodeEntry (expPowerSum (packedPowersUpTo P id 32) n r) := by
  unfold expPowerSum
  rw [listSum_range_eq_finset, decodeEntry_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [packedPowersUpTo_at32 _ _ _ (Finset.mem_range.mp hi), mul_comm, decodeEntry_mul, Nat.cast_pow]
  exact mul_le_mul' le_rfl (packedPower_dom P exactP bounds id (by simp) i r)

private theorem scaledHarmonicCharge_dom (h factor expansion : ℕ) :
    (h : ℝ≥0∞) / (10 ^ 6 : ℝ≥0∞) * decodeEntry factor * decodeEntry expansion ≤
      decodeEntry (scaledHarmonicCharge h factor expansion) := by
  let den : ℕ := majorantScale * 10 ^ 6
  have positive : 0 < den := by norm_num [den, majorantScale]
  have upper := div_le_upwardDiv (h * factor * expansion) den positive
  have castBound := div_le_div_of_nonneg_right upper (show 0 ≤ (majorantScale : ℝ≥0) from zero_le)
  have rearrange : (h : ℝ≥0) / (10 ^ 6 : ℝ≥0) * decodeScaled majorantScale factor *
      decodeScaled majorantScale expansion =
        ((((h * factor * expansion : ℕ) : ℝ≥0) / (den : ℝ≥0)) / (majorantScale : ℝ≥0)) := by
    simp only [decodeScaled, div_mul_div_comm, div_div, den, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have realBound := rearrange.le.trans castBound
  have tenNonzero : (10 ^ 6 : ℝ≥0) ≠ 0 := by norm_num
  simpa only [decodeEntry, scaledHarmonicCharge, den, decodeScaled, ENNReal.coe_mul,
    ENNReal.coe_div tenNonzero, ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat] using
    ENNReal.coe_le_coe.mpr realBound

private theorem shiftedSlotIndex_eq (r : ZMod 20) (shift : ℤ) :
    (show ZMod 20 from shiftedSlotIndex r shift) = r - (shift : ZMod 20) := by
  let x := (r.val : ℤ) - shift
  have upper : x % 20 < 20 := Int.emod_lt_of_pos x (by decide)
  have nonneg : 0 ≤ x % 20 := Int.emod_nonneg x (by decide)
  have valInt : (((x : ℤ) : ZMod 20).val : ℤ) = x % 20 := ZMod.val_intCast x
  have valNat : ((x : ℤ) : ZMod 20).val = (x % 20).toNat := by omega
  have fit : (x % 20).toNat < 20 := by omega
  have modCast : (x : ZMod 20) = r - (shift : ZMod 20) := by
    dsimp only [x]
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  apply ZMod.val_injective 20
  rw [← modCast, valNat]
  change ((x % 20).toNat % 20) = _
  exact Nat.mod_eq_of_lt fit


private theorem foldLaurent_add (m : ℕ) (a b : ℤ → ℝ≥0∞) (r : ZMod m) :
    foldLaurent m (fun n => a n + b n) r = foldLaurent m a r + foldLaurent m b r := by
  unfold foldLaurent
  rw [← ENNReal.tsum_add]
  exact tsum_congr fun n => by split_ifs <;> simp_all

private theorem foldLaurent_mul_left (m : ℕ) (b : ℝ≥0∞) (a : ℤ → ℝ≥0∞) (r : ZMod m) :
    foldLaurent m (fun n => b * a n) r = b * foldLaurent m a r := by
  unfold foldLaurent
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => by split_ifs <;> simp_all

private theorem foldLaurent_div (m : ℕ) (a : ℤ → ℝ≥0∞) (b : ℝ≥0∞) (r : ZMod m) :
    foldLaurent m (fun n => a n / b) r = foldLaurent m a r / b := by
  simp_rw [div_eq_mul_inv, mul_comm _ b⁻¹]
  exact foldLaurent_mul_left m _ _ _

private theorem foldLaurent_tsum {ι : Type*} (m : ℕ) (a : ι → ℤ → ℝ≥0∞) (r : ZMod m) :
    foldLaurent m (fun n => ∑' i, a i n) r = ∑' i, foldLaurent m (a i) r := by
  unfold foldLaurent
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun n => ?_
  by_cases same : (n : ZMod m) = r <;> simp [same]

private theorem foldLaurent_shift (m : ℕ) (a : ℤ → ℝ≥0∞) (j : ℤ) (r : ZMod m) :
    foldLaurent m (fun n => a (n - j)) r = foldLaurent m a (r - (j : ZMod m)) := by
  let e : ℤ ≃ ℤ := Equiv.addRight j
  unfold foldLaurent
  rw [← e.tsum_eq]
  refine tsum_congr fun n => ?_
  have same : ((n : ZMod m) + (j : ZMod m) = r) ↔ (n : ZMod m) = r - (j : ZMod m) :=
    eq_sub_iff_add_eq.symm
  simp [e, same]

def dividedLaurentPower (a : ℤ → ℝ≥0∞) (d : ℕ → ℕ) : ℕ → ℤ → ℝ≥0∞
  | 0 => fun n => if n = 0 then 1 else 0
  | k + 1 => fun n => laurentConvolution (dividedLaurentPower a d k) a n / (d (k + 1) : ℝ≥0∞)

private theorem dividedLaurentPower_fold {m : ℕ} [NeZero m] (a : ℤ → ℝ≥0∞)
    (d : ℕ → ℕ) (k : ℕ) (r : ZMod m) :
    foldLaurent m (dividedLaurentPower a d k) r =
      dividedCyclicPower (foldLaurent m a) d k r := by
  induction k generalizing r with
  | zero =>
    simp only [dividedLaurentPower, dividedCyclicPower, foldLaurent]
    rw [tsum_eq_single 0]
    · simp [eq_comm]
    · intro n nz; simp [nz]
  | succ k ih =>
    rw [dividedLaurentPower, dividedCyclicPower, foldLaurent_div, foldLaurent_convolution]
    congr 2
    exact funext ih

/-- The nonnegative majorant in (11). The supplied weights are the
signed coefficient caps times their endpoint exponential factors of the source. Both signs occur once for each
positive absolute frequency. -/
def charge11 (t : ℕ) (P : ℤ → ℝ≥0∞) (weight : ℕ → Bool → ℝ≥0∞) (n : ℤ) : ℝ≥0∞ :=
  let Q : ℤ → ℝ≥0∞ := fun i => (i.natAbs : ℝ≥0∞) * P i
  let term (j : ℕ) (negative : Bool) :=
    weight j negative * ∑' k : ℕ, (j : ℝ≥0∞) ^ k *
      dividedLaurentPower P id k (n - harmonicIndex j negative)
  ((n - (t : ℤ)).natAbs : ℝ≥0∞) * P n +
    (∑' i : ℕ, dividedLaurentPower Q (fun _ => 1) (i + 2) n / ((i + 2 : ℕ) : ℝ≥0∞)) +
    (∑' j : ℕ, (term (j + 1) false + term (j + 1) true))

def exactHarmonicTerm (P : ZMod 20 → ℝ≥0∞) (weight : ℕ → Bool → ℝ≥0∞)
    (j : ℕ) (negative : Bool) (r : ZMod 20) : ℝ≥0∞ :=
  weight j negative * ∑' k : ℕ, exactExpTerm P j k (r - (harmonicIndex j negative : ZMod 20))

/-- The displayed Laurent formula (11) commutes exactly with cyclic folding.
The signed translation subtracts the source harmonic from the output residue. -/
theorem fold_charge11 (t : ℕ) (P : ℤ → ℝ≥0∞) (weight : ℕ → Bool → ℝ≥0∞) (r : ZMod 20) :
    foldLaurent 20 (charge11 t P weight) r =
      foldLaurent 20 (fun n => ((n - (t : ℤ)).natAbs : ℝ≥0∞) * P n) r +
      (∑' i : ℕ, exactLogTerm (foldLaurent 20 (fun n => (n.natAbs : ℝ≥0∞) * P n)) (i + 2) r) +
      (∑' j : ℕ, (exactHarmonicTerm (foldLaurent 20 P) weight (j + 1) false r +
        exactHarmonicTerm (foldLaurent 20 P) weight (j + 1) true r)) := by
  unfold charge11
  rw [foldLaurent_add, foldLaurent_add, foldLaurent_tsum, foldLaurent_tsum]
  simp only [foldLaurent_div, dividedLaurentPower_fold, foldLaurent_add, foldLaurent_mul_left,
    foldLaurent_tsum, foldLaurent_shift, exactLogTerm, exactHarmonicTerm, exactExpTerm]

private theorem splitNonnegativeSeries (f : ℕ → ℝ≥0∞) (cutoff : ℕ) :
    (∑' i : ℕ, f i) = (∑ i ∈ Finset.range cutoff, f i) + ∑' i : ℕ, f (i + cutoff) := by
  have tail : HasSum (fun i : ℕ => f (i + cutoff)) (∑' i : ℕ, f (i + cutoff)) :=
    ENNReal.summable.hasSum
  exact tail.sum_range_add.tsum_eq

/-- Certified upper weight for one retained harmonic, before its shifted
exponential in P is multiplied in. -/
def numericHarmonicWeight (t : ℕ) (lower upper : ℤ) (n : ℕ) (negative : Bool) : ℝ≥0∞ :=
  (coefficientMillionths t negative n : ℝ≥0∞) / (10 ^ 6 : ℝ≥0∞) *
    decodeEntry (scaledCeil (expUpperRational (expArgument lower upper n negative)))

/-- The coefficient table and the proved scalar exponential routine suffice
for the exact weight cap used at this call site. -/
theorem numericHarmonicWeight_dom (t : ℕ) (lower upper : ℤ) (n : ℕ) (negative : Bool)
    (H : ℝ≥0∞) (Hcap : H ≤ (coefficientMillionths t negative n : ℝ≥0∞) / (10 ^ 6 : ℝ≥0∞))
    (argumentBound : |expArgument lower upper n negative| ≤ 4) :
    H * ENNReal.ofReal (Real.exp (expArgument lower upper n negative : ℚ)) ≤
      numericHarmonicWeight t lower upper n negative := by
  have expBound := expUpperRational_sound argumentBound
  have boundNonneg : 0 ≤ expUpperRational (expArgument lower upper n negative) := by
    exact_mod_cast (Real.exp_pos _).le.trans expBound
  exact mul_le_mul' Hcap ((ENNReal.ofReal_le_ofReal expBound).trans (ceilEntry _ boundNonneg))

private theorem numericHarmonicCharge_dom (P : PackedMajorantRow) (p : ZMod 20 → ℝ≥0∞)
    (pCap : ∀ r, p r ≤ decodeEntry (packedSlot P r)) (t : ℕ) (lower upper : ℤ)
    (weight : ℕ → Bool → ℝ≥0∞) (n : ℕ) (negative : Bool) (r : ZMod 20)
    (weightCap : weight n negative ≤ numericHarmonicWeight t lower upper n negative)
    (expTail : ∀ residue, (∑' k : ℕ, exactExpTerm p n (k + 33) residue) ≤
      boundRat (expPowerRemainder n)) :
    exactHarmonicTerm p weight n negative r ≤
      decodeEntry (numericHarmonicCharge (packedPowersUpTo P id 32) t lower upper n negative r) := by
  let residue : ZMod 20 := r - (harmonicIndex n negative : ZMod 20)
  have expansion : (∑' k : ℕ, exactExpTerm p n k residue) ≤
      decodeEntry (expPowerSum (packedPowersUpTo P id 32) n residue +
        scaledCeil (expPowerRemainder n)) := by
    rw [splitNonnegativeSeries _ 33, decodeEntry_add]
    refine add_le_add (expPowerSum_dom P p pCap n residue) ((expTail residue).trans ?_)
    exact ceilEntry _ (by unfold expPowerRemainder; unfold majorantPCap; positivity)
  have shift : (show ZMod 20 from shiftedSlotIndex r (harmonicIndex n negative)) = residue :=
    shiftedSlotIndex_eq r _
  unfold exactHarmonicTerm
  refine (mul_le_mul' weightCap expansion).trans ?_
  unfold numericHarmonicWeight numericHarmonicCharge numericHarmonicRow
  simp only [packedSlot, Vector.getElem_ofFn]
  change _ ≤ decodeEntry (scaledHarmonicCharge _ _
    (expPowerSum (packedPowersUpTo P id 32) n
      (show ZMod 20 from shiftedSlotIndex r (harmonicIndex n negative)) + _))
  rw [shift]
  exact scaledHarmonicCharge_dom _ _ _

/-- The exact Laurent expression (11) is bounded by the very integer row
used in `replayMajorantCellRow`. The inputs are individual envelopes:
three initial folded rows, the twenty coefficient-times-exponential caps,
and the three stated series tail bounds. No assumption on the final cap
or on (7) is made. -/
theorem assembleMajorantRow_dom (t : ℕ) (lower upper : ℤ) (P Q D₀ : PackedMajorantRow)
    (a : ℤ → ℝ≥0∞) (weight : ℕ → Bool → ℝ≥0∞)
    (pCap : ∀ r, foldLaurent 20 a r ≤ decodeEntry (packedSlot P r))
    (qCap : ∀ r, foldLaurent 20 (fun n => (n.natAbs : ℝ≥0∞) * a n) r ≤
      decodeEntry (packedSlot Q r))
    (dCap : ∀ r, foldLaurent 20 (fun n => ((n - (t : ℤ)).natAbs : ℝ≥0∞) * a n) r ≤
      decodeEntry (packedSlot D₀ r))
    (weights : ∀ i < 10, ∀ negative, weight (i + 1) negative ≤
      numericHarmonicWeight t lower upper (i + 1) negative)
    (logTail : ∀ r, (∑' i : ℕ,
      exactLogTerm (foldLaurent 20 (fun n => (n.natAbs : ℝ≥0∞) * a n)) (i + 33) r) ≤
        boundRat logSeriesRemainder)
    (expTail : ∀ i < 10, ∀ r, (∑' k : ℕ, exactExpTerm (foldLaurent 20 a) (i + 1) (k + 33) r) ≤
      boundRat (expPowerRemainder (i + 1)))
    (outerTail : ∀ r, (∑' i : ℕ, (
      exactHarmonicTerm (foldLaurent 20 a) weight (i + 11) false r +
      exactHarmonicTerm (foldLaurent 20 a) weight (i + 11) true r)) ≤
        boundRat outerSeriesRemainder)
    (geometric : outerGeometricRatio < 1) (r : ZMod 20) :
    foldLaurent 20 (charge11 t a weight) r ≤
      decodeEntry (packedSlot (assembleMajorantRow t lower upper P Q D₀) r) := by
  let p := foldLaurent 20 a
  let q := foldLaurent 20 (fun n => (n.natAbs : ℝ≥0∞) * a n)
  let logTerm (i : ℕ) := exactLogTerm q (i + 2) r
  let harmonic (i : ℕ) := exactHarmonicTerm p weight (i + 1) false r +
    exactHarmonicTerm p weight (i + 1) true r
  let base := foldLaurent 20 (fun n => ((n - (t : ℤ)).natAbs : ℝ≥0∞) * a n) r
  have logRemainder : (∑' i : ℕ, logTerm (i + 31)) ≤ boundRat logSeriesRemainder := by
    simpa only [logTerm, q, Nat.add_assoc] using logTail r
  have harmonicRemainder : (∑' i : ℕ, harmonic (i + 10)) ≤ boundRat outerSeriesRemainder := by
    simpa only [harmonic, p, Nat.add_assoc] using outerTail r
  have logNonneg : 0 ≤ logSeriesRemainder := by norm_num [logSeriesRemainder, majorantQCap]
  have geomNonneg : 0 ≤ outerGeometricRatio := by unfold outerGeometricRatio; positivity
  have outerNonneg : 0 ≤ outerSeriesRemainder := by
    unfold outerSeriesRemainder
    exact div_nonneg (by positivity) (mul_nonneg (by norm_num) (sub_nonneg.mpr geometric.le))
  have rest :
      (∑' i : ℕ, logTerm (i + 31)) + (∑' i : ℕ, harmonic (i + 10)) ≤
        decodeEntry (scaledCeil (logSeriesRemainder + outerSeriesRemainder)) := by
    exact (add_le_add logRemainder harmonicRemainder).trans
      ((boundRat_add logNonneg outerNonneg).ge.trans (ceilEntry _ (add_nonneg logNonneg outerNonneg)))
  have retained :
      (∑ i ∈ Finset.range 10, harmonic i) ≤
        ∑ i ∈ Finset.range 10,
          (decodeEntry (numericHarmonicCharge (packedPowersUpTo P id 32) t lower upper (i + 1) false r) +
          decodeEntry (numericHarmonicCharge (packedPowersUpTo P id 32) t lower upper (i + 1) true r)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    exact add_le_add
      (numericHarmonicCharge_dom P p pCap t lower upper weight _ false r (weights i hi' false) (expTail i hi'))
      (numericHarmonicCharge_dom P p pCap t lower upper weight _ true r (weights i hi' true) (expTail i hi'))
  rw [fold_charge11]
  change base + (∑' i : ℕ, logTerm i) + (∑' i : ℕ, harmonic i) ≤ _
  rw [splitNonnegativeSeries logTerm 31, splitNonnegativeSeries harmonic 10]
  calc
    _ = base + (∑ i ∈ Finset.range 31, logTerm i) + (∑ i ∈ Finset.range 10, harmonic i) +
        ((∑' i : ℕ, logTerm (i + 31)) + (∑' i : ℕ, harmonic (i + 10))) := by ac_rfl
    _ ≤ _ := by
      simp only [assembleMajorantRow, packedSlot, Vector.getElem_ofFn, List.map_map,
        Function.comp_apply, listSum_range_eq_finset, decodeEntry_add, decodeEntry_sum]
      exact add_le_add (add_le_add (add_le_add (dCap r) (logPowerSum_dom Q q qCap r)) retained) rest


/-- Sum of the 20 coefficients of a folded nonnegative array. -/
def cyclicMass (a : ZMod 20 → ℝ≥0∞) : ℝ≥0∞ := ∑ r : ZMod 20, a r

theorem cyclicConvolution_mass (a b : ZMod 20 → ℝ≥0∞) :
    cyclicMass (cyclicConvolution a b) = cyclicMass a * cyclicMass b := by
  unfold cyclicMass cyclicConvolution
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  have translate := Equiv.sum_comp (Equiv.addRight (-j)) b
  simpa only [Equiv.coe_addRight, sub_eq_add_neg] using congrArg (fun x => a j * x) translate

private theorem cyclicMass_mul (a : ZMod 20 → ℝ≥0∞) (b : ℝ≥0∞) :
    cyclicMass (fun j => b * a j) = b * cyclicMass a := by
  simp only [cyclicMass, Finset.mul_sum]

private theorem cyclicMass_div (a : ZMod 20 → ℝ≥0∞) (b : ℝ≥0∞) :
    cyclicMass (fun j => a j / b) = cyclicMass a / b := by
  simp only [cyclicMass, div_eq_mul_inv, Finset.sum_mul]

private theorem cyclicMass_entry (a : ZMod 20 → ℝ≥0∞) (r : ZMod 20) :
    a r ≤ cyclicMass a :=
  Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ r)

private theorem dividedQ_mass (Q : ZMod 20 → ℝ≥0∞) (k : ℕ) :
    cyclicMass (dividedCyclicPower Q (fun _ => 1) k) = (cyclicMass Q) ^ k := by
  induction k with
  | zero => simp [dividedCyclicPower, cyclicMass]
  | succ k ih =>
    rw [dividedCyclicPower, cyclicMass_div, cyclicConvolution_mass, ih, pow_succ]
    simp

private theorem expTerm_mass_zero (P : ZMod 20 → ℝ≥0∞) (n : ℕ) :
    cyclicMass (exactExpTerm P n 0) = 1 := by
  simp [exactExpTerm, dividedCyclicPower, cyclicMass]

private theorem expTerm_mass_succ (P : ZMod 20 → ℝ≥0∞) (n k : ℕ) :
    cyclicMass (exactExpTerm P n (k + 1)) =
      (cyclicMass (exactExpTerm P n k) * ((n : ℝ≥0∞) * cyclicMass P)) /
        ((k + 1 : ℕ) : ℝ≥0∞) := by
  have expand : exactExpTerm P n (k + 1) = fun r =>
      (n : ℝ≥0∞) ^ (k + 1) * (cyclicConvolution (dividedCyclicPower P id k) P r /
        ((k + 1 : ℕ) : ℝ≥0∞)) := rfl
  have previous : exactExpTerm P n k = fun r =>
      (n : ℝ≥0∞) ^ k * dividedCyclicPower P id k r := rfl
  rw [expand, previous, cyclicMass_mul, cyclicMass_mul, cyclicMass_div, cyclicConvolution_mass, pow_succ]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- The logarithm tail uses (1/k le 1) for (kge33). A coefficient is
at most the total nonnegative mass, and total mass multiplies exactly. -/
theorem logSeriesRemainder_dom (Q : ZMod 20 → ℝ≥0∞)
    (massBound : cyclicMass Q ≤ boundRat majorantQCap) (r : ZMod 20) :
    (∑' i : ℕ, exactLogTerm Q (i + 33) r) ≤ boundRat logSeriesRemainder := by
  let q := boundRat majorantQCap
  have each (i : ℕ) : exactLogTerm Q (i + 33) r ≤ q ^ (i + 33) := by
    have d : 1 ≤ ((i + 33 : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ i + 33 by omega)
    have divide : dividedCyclicPower Q (fun _ => 1) (i + 33) r / ((i + 33 : ℕ) : ℝ≥0∞) ≤
        dividedCyclicPower Q (fun _ => 1) (i + 33) r := by
      simpa only [div_one] using
        (ENNReal.div_le_div_left d (dividedCyclicPower Q (fun _ => 1) (i + 33) r))
    exact divide.trans ((cyclicMass_entry _ _).trans
      ((dividedQ_mass Q _).le.trans (pow_le_pow_left' massBound _)))
  calc
    _ ≤ ∑' i : ℕ, q ^ (i + 33) := ENNReal.tsum_le_tsum each
    _ = q ^ 33 / (1 - q) := by
      simp_rw [Nat.add_comm _ 33, pow_add]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, div_eq_mul_inv]
    _ = boundRat logSeriesRemainder := by
      simp only [q, boundRat, logSeriesRemainder, Rat.cast_div, Rat.cast_pow, Rat.cast_sub, Rat.cast_one]
      rw [ENNReal.ofReal_div_of_pos (by norm_num [majorantQCap]), ENNReal.ofReal_pow
        (by norm_num [majorantQCap]), ENNReal.ofReal_sub 1 (by norm_num [majorantQCap]),
        ENNReal.ofReal_one]

private theorem expTerm_mass_bound (P : ZMod 20 → ℝ≥0∞) (n : ℕ) {x : ℝ}
    (nonneg : 0 ≤ x) (weightedMass : (n : ℝ≥0∞) * cyclicMass P ≤ ENNReal.ofReal x) (k : ℕ) :
    cyclicMass (exactExpTerm P n k) ≤ ENNReal.ofReal (x ^ k / (k.factorial : ℝ)) := by
  induction k with
  | zero => simp [expTerm_mass_zero]
  | succ k ih =>
    have dpos : 0 < (k + 1 : ℝ) := by positivity
    have termNonneg : 0 ≤ x ^ k / (k.factorial : ℝ) := by positivity
    have recTerm : x ^ (k + 1) / ((k + 1).factorial : ℝ) =
        (x ^ k / (k.factorial : ℝ)) * x / (k + 1 : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [expTerm_mass_succ, recTerm, ENNReal.ofReal_div_of_pos dpos, ENNReal.ofReal_mul termNonneg]
    simpa only [Nat.cast_add, Nat.cast_one, ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one] using
      ENNReal.div_le_div_right (mul_le_mul' ih weightedMass) ((k + 1 : ℕ) : ℝ≥0∞)

private theorem factorialTail_term {x : ℝ} (nonneg : 0 ≤ x) (small : x ≤ 17) (i : ℕ) :
    x ^ (33 + i) / ((33 + i).factorial : ℝ) ≤
      (x ^ 33 / ((33 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    let k := 33 + i
    have kp : 0 < (k + 1 : ℝ) := by positivity
    have h33 : (33 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 33 ≤ k by omega)
    have half : x / (k + 1 : ℝ) ≤ 1 / 2 := (div_le_iff₀ kp).2 (by linarith)
    have step : x ^ (k + 1) / ((k + 1).factorial : ℝ) =
        (x ^ k / (k.factorial : ℝ)) * (x / (k + 1 : ℝ)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    change x ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ _
    rw [step, pow_succ (1 / 2 : ℝ) i, ← mul_assoc]
    exact mul_le_mul ih half (by positivity) (by positivity)

/-- The first omitted exponential term is at k=33. At all larger k the
successive-term ratio is at most 1/2 for the retained harmonics. -/
theorem expPowerRemainder_dom (P : ZMod 20 → ℝ≥0∞) (n : ℕ) (retained : n ≤ 10)
    (massBound : cyclicMass P ≤ boundRat majorantPCap) (r : ZMod 20) :
    (∑' i : ℕ, exactExpTerm P n (i + 33) r) ≤ boundRat (expPowerRemainder n) := by
  let x : ℝ := (n : ℝ) * (majorantPCap : ℝ)
  let first : ℝ := x ^ 33 / ((33 : ℕ).factorial : ℝ)
  have nx : 0 ≤ x := by unfold x majorantPCap; positivity
  have limit : x ≤ 17 := by
    have hn : (n : ℝ) ≤ 10 := by exact_mod_cast retained
    norm_num [x, majorantPCap]
    linarith
  have weightedMass : (n : ℝ≥0∞) * cyclicMass P ≤ ENNReal.ofReal x := by
    rw [show ENNReal.ofReal x = (n : ℝ≥0∞) * boundRat majorantPCap from by
      unfold x boundRat
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]]
    exact mul_le_mul' le_rfl massBound
  have each (i : ℕ) : exactExpTerm P n (i + 33) r ≤
      ENNReal.ofReal first * (ENNReal.ofReal (1 / 2 : ℝ)) ^ i := by
    refine (cyclicMass_entry _ _).trans ((expTerm_mass_bound P n nx weightedMass _).trans ?_)
    rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul (by unfold first; positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [Nat.add_comm i 33, first] using (factorialTail_term nx limit i))
  calc
    _ ≤ ∑' i : ℕ, ENNReal.ofReal first * ENNReal.ofReal (1 / 2 : ℝ) ^ i :=
      ENNReal.tsum_le_tsum each
    _ = ENNReal.ofReal first * (1 - ENNReal.ofReal (1 / 2 : ℝ))⁻¹ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = boundRat (expPowerRemainder n) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)]
      unfold boundRat expPowerRemainder first x
      push_cast
      congr 1
      ring


/-- The guarded rational row-mass comparison controls the actual folded
mass whenever the decoded entries dominate it. -/
theorem cyclicMass_le_of_packed (row : PackedMajorantRow) (a : ZMod 20 → ℝ≥0∞)
    (bounds : ∀ r, a r ≤ decodeEntry (packedSlot row r)) (cap : ℚ)
    (rowBound : (rowMass row : ℚ) ≤ (majorantScale : ℚ) * cap) :
    cyclicMass a ≤ boundRat cap := by
  have sumEq := List.sum_toFinset (packedSlot row) (List.nodup_finRange 20)
  rw [List.toFinset_finRange] at sumEq
  have massLe : cyclicMass a ≤ decodeEntry (rowMass row) := by
    unfold cyclicMass rowMass
    rw [← sumEq, decodeEntry_sum]
    exact Finset.sum_le_sum fun r _ => bounds r
  refine massLe.trans ?_
  unfold decodeEntry boundRat
  rw [ENNReal.coe_nnreal_eq]
  apply ENNReal.ofReal_le_ofReal
  simp only [decodeScaled, NNReal.coe_div, NNReal.coe_natCast]
  apply (div_le_iff₀ (by norm_num [majorantScale])).2
  rw [mul_comm]
  exact_mod_cast rowBound

private theorem expSeriesEntry_dom (P : ZMod 20 → ℝ≥0∞) (n : ℕ)
    (massBound : cyclicMass P ≤ boundRat majorantPCap) (r : ZMod 20) :
    (∑' k : ℕ, exactExpTerm P n k r) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * (majorantPCap : ℝ))) := by
  let x : ℝ := (n : ℝ) * (majorantPCap : ℝ)
  have nx : 0 ≤ x := by unfold x majorantPCap; positivity
  have weightedMass : (n : ℝ≥0∞) * cyclicMass P ≤ ENNReal.ofReal x := by
    unfold x
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    exact mul_le_mul' le_rfl massBound
  have seriesEq : Real.exp x = ∑' k : ℕ, x ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  change _ ≤ ENNReal.ofReal (Real.exp x)
  rw [seriesEq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (Real.summable_pow_div_factorial x)]
  exact ENNReal.tsum_le_tsum (fun k => (cyclicMass_entry _ _).trans
    (expTerm_mass_bound P n nx weightedMass k))

private theorem outerTrueRatio_le :
    ENNReal.ofReal (Real.exp (593 / 1000) / 6) ≤ boundRat outerGeometricRatio := by
  let x : ℚ := 593 / 1000
  have h := expUpperRational_sound (x := x) (by norm_num [x])
  have nx : 0 ≤ expUpperRational x := by exact_mod_cast (Real.exp_pos _).le.trans h
  have u := le_scaledCeil_decode nx
  have inputEq : (x : ℝ) = 593 / 1000 := by norm_num [x]
  rw [← inputEq]
  unfold boundRat
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((scaledCeil (expUpperRational x) : ℝ) / (majorantScale : ℝ)) / 6 :=
      div_le_div_of_nonneg_right (h.trans u) (by norm_num)
    _ = _ := by
      unfold outerGeometricRatio x
      push_cast
      ring

/-- After multiplying the outer Fourier cap by the mass of its shifted
inner exponential, the rate is `exp (0.323+0.27)/6`, not `1/6`. -/
private theorem outerTerm_dom (P : ZMod 20 → ℝ≥0∞) (massBound : cyclicMass P ≤ boundRat majorantPCap)
    (weight : ℕ → Bool → ℝ≥0∞) (n : ℕ) (large : 11 ≤ n) (negative : Bool)
    (weightCap : weight n negative ≤ ENNReal.ofReal ((3000 / (n : ℝ)) *
      (1 / 6 : ℝ) ^ n * Real.exp ((n : ℝ) * (323 / 1000)))) (r : ZMod 20) :
    exactHarmonicTerm P weight n negative r ≤ boundRat (3000 / 11) *
      (boundRat outerGeometricRatio) ^ n := by
  let g : ℝ := Real.exp (593 / 1000) / 6
  have n11 : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast large
  have scalar : (3000 / (n : ℝ)) * (1 / 6 : ℝ) ^ n * Real.exp ((n : ℝ) * (323 / 1000)) *
      Real.exp ((n : ℝ) * (majorantPCap : ℝ)) = (3000 / (n : ℝ)) * g ^ n := by
    have slope : (n : ℝ) * (323 / 1000) + (n : ℝ) * (majorantPCap : ℝ) =
        (n : ℝ) * (593 / 1000) := by norm_num [majorantPCap]; ring
    rw [mul_assoc ((3000 / (n : ℝ)) * (1 / 6 : ℝ) ^ n), ← Real.exp_add, slope, Real.exp_nat_mul]
    unfold g
    simp only [div_eq_mul_inv]
    ring
  have pnonneg : 0 ≤ (3000 / (n : ℝ)) * (1 / 6 : ℝ) ^ n * Real.exp ((n : ℝ) * (323 / 1000)) :=
    by positivity
  have coef : ENNReal.ofReal (3000 / (n : ℝ)) ≤ boundRat (3000 / 11) := by
    apply ENNReal.ofReal_le_ofReal
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) n11).trans_eq (by norm_num)
  have trueG : ENNReal.ofReal g ≤ boundRat outerGeometricRatio := outerTrueRatio_le
  unfold exactHarmonicTerm
  calc
    _ ≤ _ := mul_le_mul' weightCap (expSeriesEntry_dom P n massBound _)
    _ = ENNReal.ofReal ((3000 / (n : ℝ)) * g ^ n) := by
      rw [← ENNReal.ofReal_mul pnonneg, scalar]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 3000 / (n : ℝ)),
        ENNReal.ofReal_pow (by unfold g; positivity)]
      exact mul_le_mul' coef (pow_le_pow_left' trueG n)

/-- Both signs contribute a geometric tail beginning at n=11. This
discharges the large-harmonic input to the finite assembly. -/
theorem outerSeriesRemainder_dom (P : ZMod 20 → ℝ≥0∞)
    (massBound : cyclicMass P ≤ boundRat majorantPCap) (weight : ℕ → Bool → ℝ≥0∞)
    (weightCap : ∀ n ≥ 11, ∀ negative, weight n negative ≤ ENNReal.ofReal ((3000 / (n : ℝ)) *
      (1 / 6 : ℝ) ^ n * Real.exp ((n : ℝ) * (323 / 1000))))
    (geometric : outerGeometricRatio < 1) (r : ZMod 20) :
    (∑' i : ℕ, (exactHarmonicTerm P weight (i + 11) false r +
      exactHarmonicTerm P weight (i + 11) true r)) ≤ boundRat outerSeriesRemainder := by
  let B := boundRat outerGeometricRatio
  have iBound (i : ℕ) :
      exactHarmonicTerm P weight (i + 11) false r +
      exactHarmonicTerm P weight (i + 11) true r ≤ boundRat (6000 / 11) * B ^ (i + 11) := by
    have h : 11 ≤ i + 11 := by omega
    refine (add_le_add (outerTerm_dom P massBound weight _ h false (weightCap _ h false) r)
      (outerTerm_dom P massBound weight _ h true (weightCap _ h true) r)).trans_eq ?_
    rw [← add_mul, ← boundRat_add (by norm_num : (0 : ℚ) ≤ 3000 / 11)
      (by norm_num : (0 : ℚ) ≤ 3000 / 11)]
    norm_num [B]
  have Bnonneg : 0 ≤ outerGeometricRatio := by unfold outerGeometricRatio; positivity
  have Bpositive : 0 < (1 - (outerGeometricRatio : ℝ)) := sub_pos.mpr (by exact_mod_cast geometric)
  calc
    _ ≤ ∑' i : ℕ, boundRat (6000 / 11) * B ^ (i + 11) := ENNReal.tsum_le_tsum iBound
    _ = boundRat (6000 / 11) * B ^ 11 / (1 - B) := by
      simp_rw [Nat.add_comm _ 11, pow_add, ← mul_assoc]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      simp only [div_eq_mul_inv]
    _ = boundRat outerSeriesRemainder := by
      have rid : outerSeriesRemainder =
          (6000 / 11) * outerGeometricRatio ^ 11 / (1 - outerGeometricRatio) := by
        unfold outerSeriesRemainder
        rw [← div_div]
        ring
      rw [rid]
      unfold B boundRat
      simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat]
      rw [ENNReal.ofReal_div_of_pos Bpositive, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6000 / 11),
        ENNReal.ofReal_pow (by exact_mod_cast Bnonneg : 0 ≤ (outerGeometricRatio : ℝ)),
        ENNReal.ofReal_sub 1 (by exact_mod_cast Bnonneg), ENNReal.ofReal_one]


private theorem slotOfIndex_eq (j : ℤ) : (show ZMod 20 from slotOfIndex j) = (j : ZMod 20) := by
  have fits : (j % 20).toNat < 20 := by
    have := Int.emod_lt_of_pos j (by decide : (0 : ℤ) < 20)
    omega
  have valInt : (((j : ℤ) : ZMod 20).val : ℤ) = j % 20 := ZMod.val_intCast j
  apply ZMod.val_injective 20
  change (j % 20).toNat % 20 = _
  rw [Nat.mod_eq_of_lt fits]
  omega

private theorem initialTail_closedForm :
    (∑' i : ℕ, ENNReal.ofReal
      (4 * ((i : ℝ) + 19) * (majorantRatio : ℝ) ^ (i + 17))) = boundRat initialTail := by
  let r : ℝ := majorantRatio
  have r0 : 0 ≤ r := by norm_num [r, majorantRatio]
  have r1 : r < 1 := by norm_num [r, majorantRatio]
  have normLt : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg r0] using r1
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one normLt
  have h2 := (hasSum_geometric_of_lt_one r0 r1).mul_left (19 : ℝ)
  have tail := (h1.add h2).mul_left (4 * r ^ 17)
  let summand (i : ℕ) := 4 * ((i : ℝ) + 19) * r ^ (i + 17)
  have formula : HasSum summand (4 * r ^ 17 * (r / (1 - r) ^ 2 + 19 * (1 - r)⁻¹)) := by
    convert tail using 1
    funext i
    simp only [summand, pow_add]
    ring
  change (∑' i : ℕ, ENNReal.ofReal (summand i)) = _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by unfold summand; positivity) formula.summable,
    formula.tsum_eq]
  unfold boundRat initialTail
  push_cast
  congr 1
  unfold r
  have den : (1 - (majorantRatio : ℝ)) ≠ 0 := by norm_num [majorantRatio]
  field_simp
  ring

/-- Split the zero-free Laurent row into its positive and negative modes.
This avoids assuming any symmetry between them. -/
private theorem fold_nonzero_modes (a : ℤ → ℝ≥0∞) (zero : a 0 = 0) (out : ZMod 20) :
    foldLaurent 20 a out = ∑' i : ℕ, (
      (if (harmonicIndex (i + 1) false : ZMod 20) = out then a (harmonicIndex (i + 1) false) else 0) +
      (if (harmonicIndex (i + 1) true : ZMod 20) = out then a (harmonicIndex (i + 1) true) else 0)) := by
  let f (n : ℤ) := if (n : ZMod 20) = out then a n else 0
  have z : f 0 = 0 := by simp [f, zero]
  have nonnegPart : (∑' i : ℕ, f (i : ℤ)) = ∑' i : ℕ, f ((i + 1 : ℕ) : ℤ) := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [Nat.cast_zero, z, zero_add]
  unfold foldLaurent
  change ∑' i : ℤ, f i = _
  rw [tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable,
    nonnegPart, ← ENNReal.tsum_add]
  exact tsum_congr fun i => by simp [f, harmonicIndex, Nat.cast_add]

/-- Every initialized integer row is a sound folded cap: keep each of the
32 signed small terms in its own residue and bound all far modes together. -/
theorem initialMajorantRow_dom (a : ℤ → ℝ≥0∞) (zero : a 0 = 0) (cap : ℕ → Bool → ℚ)
    (near : ∀ i < 16, ∀ negative, 0 ≤ cap (i + 1) negative ∧
      a (harmonicIndex (i + 1) negative) ≤ boundRat (cap (i + 1) negative))
    (far : ∀ i : ℕ, a (harmonicIndex (i + 17) false) + a (harmonicIndex (i + 17) true) ≤
      ENNReal.ofReal (4 * ((i : ℝ) + 19) * (majorantRatio : ℝ) ^ (i + 17)))
    (out : ZMod 20) :
    foldLaurent 20 a out ≤ decodeEntry (packedSlot (initialMajorantRow cap) out) := by
  let mode (i : ℕ) (negative : Bool) :=
    if (harmonicIndex (i + 1) negative : ZMod 20) = out then a (harmonicIndex (i + 1) negative) else 0
  have modeLe (i : ℕ) (negative : Bool) : mode i negative ≤ a (harmonicIndex (i + 1) negative) := by
    unfold mode
    split <;> simp
  have nearLe (i : ℕ) (hi : i < 16) (negative : Bool) :
      mode i negative ≤ decodeEntry (initialSlotCharge cap (i + 1) negative out) := by
    have matchSlot : (slotOfIndex (harmonicIndex (i + 1) negative) : Fin 20) = (show Fin 20 from out) ↔
        (harmonicIndex (i + 1) negative : ZMod 20) = out := by
      change ((show ZMod 20 from slotOfIndex (harmonicIndex (i + 1) negative)) = out) ↔ _
      rw [slotOfIndex_eq]
    by_cases good : (harmonicIndex (i + 1) negative : ZMod 20) = out
    · simp only [mode, initialSlotCharge, ite_eq_left good, ite_eq_left (matchSlot.mpr good)]
      exact (near i hi negative).2.trans (ceilEntry _ (near i hi negative).1)
    · simp only [mode, ite_eq_right good]
      exact zero_le
  have sumNear : (∑ i ∈ Finset.range 16, (mode i false + mode i true)) ≤
      ∑ i ∈ Finset.range 16, (decodeEntry (initialSlotCharge cap (i + 1) false out) +
        decodeEntry (initialSlotCharge cap (i + 1) true out)) :=
    Finset.sum_le_sum (fun i hi =>
      add_le_add (nearLe i (Finset.mem_range.mp hi) false) (nearLe i (Finset.mem_range.mp hi) true))
  have sumFar : (∑' i : ℕ, (mode (i + 16) false + mode (i + 16) true)) ≤ boundRat initialTail := by
    rw [← initialTail_closedForm]
    refine ENNReal.tsum_le_tsum fun i => ?_
    exact (add_le_add (modeLe (i + 16) false) (modeLe (i + 16) true)).trans
      (by simpa only [Nat.add_assoc] using far i)
  have tailNonneg : 0 ≤ initialTail := by norm_num [initialTail, majorantRatio]
  rw [fold_nonzero_modes a zero]
  change (∑' i : ℕ, (mode i false + mode i true)) ≤ _
  rw [splitNonnegativeSeries _ 16]
  simp only [initialMajorantRow, packedSlot, Vector.getElem_ofFn, listSum_range_eq_finset,
    decodeEntry_add, decodeEntry_sum]
  exact (add_le_add sumNear (sumFar.trans (ceilEntry _ tailNonneg))).trans_eq (add_comm _ _)


private theorem harmonicIndex_abs (n : ℕ) (negative : Bool) :
    (harmonicIndex n negative).natAbs = n := by cases negative <;> simp [harmonicIndex]

private theorem initialCoefficientCap_nonneg (lower upper : ℤ)
    (lowerMin : -323 ≤ lower) (ordered : lower ≤ upper) (upperMax : upper ≤ 323)
    (n : ℕ) (negative : Bool) : 0 ≤ initialCoefficientCap lower upper n negative := by
  have a : 0 ≤ 323 - lower := by omega
  have b : 0 ≤ 323 + upper := by omega
  have c : 0 ≤ majorantRatio := by norm_num [majorantRatio]
  have d : 0 ≤ 1 - majorantRatio ^ (4 * n) :=
    sub_nonneg.mpr (pow_le_one₀ c (by norm_num [majorantRatio]))
  have aa : 0 ≤ ((323 - lower : ℤ) : ℚ) := by exact_mod_cast a
  have bb : 0 ≤ ((323 + upper : ℤ) : ℚ) := by exact_mod_cast b
  have form (x y : ℤ) (hx : 0 ≤ (x : ℚ)) (hy : 0 ≤ (y : ℚ)) :
      0 ≤ 2 * ((x : ℚ) + (y : ℚ) * majorantRatio ^ (2 * n)) * majorantRatio ^ n /
        (1000 * (1 - majorantRatio ^ (4 * n))) :=
    div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hx (mul_nonneg hy (pow_nonneg c _))))
        (pow_nonneg c _))
      (mul_nonneg (by norm_num) d)
  cases negative
  · exact form (323 - lower) (323 + upper) aa bb
  · exact form (323 + upper) (323 - lower) bb aa

private theorem initialWeightedRow_dom (lower upper : ℤ)
    (lowerMin : -323 ≤ lower) (ordered : lower ≤ upper) (upperMax : upper ≤ 323)
    (a : ℤ → ℝ≥0∞) (zero : a 0 = 0)
    (near : ∀ i < 16, ∀ negative, a (harmonicIndex (i + 1) negative) ≤
      boundRat (initialCoefficientCap lower upper (i + 1) negative))
    (far : ∀ i : ℕ, ∀ negative, a (harmonicIndex (i + 17) negative) ≤
      ENNReal.ofReal (2 * (majorantRatio : ℝ) ^ (i + 17)))
    (w : ℤ → ℕ) (smallWeight : ∀ n negative, w (harmonicIndex n negative) ≤ n + 2)
    (r : ZMod 20) :
    foldLaurent 20 (fun n => (w n : ℝ≥0∞) * a n) r ≤ decodeEntry
      (packedSlot (initialMajorantRow (fun n negative =>
        (w (harmonicIndex n negative) : ℚ) * initialCoefficientCap lower upper n negative)) r) := by
  let cap (n : ℕ) (negative : Bool) :=
    (w (harmonicIndex n negative) : ℚ) * initialCoefficientCap lower upper n negative
  let weighted (n : ℤ) := (w n : ℝ≥0∞) * a n
  refine initialMajorantRow_dom weighted (by simp [weighted, zero]) cap ?_ ?_ r
  · intro i hi negative
    have nonneg := initialCoefficientCap_nonneg lower upper lowerMin ordered upperMax (i + 1) negative
    refine ⟨mul_nonneg (Nat.cast_nonneg _) nonneg, ?_⟩
    have product : boundRat (cap (i + 1) negative) =
        (w (harmonicIndex (i + 1) negative) : ℝ≥0∞) *
          boundRat (initialCoefficientCap lower upper (i + 1) negative) := by
      unfold cap boundRat
      rw [Rat.cast_mul, Rat.cast_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [product]
    exact mul_le_mul' le_rfl (near i hi negative)
  · intro i
    let amp : ℝ := (majorantRatio : ℝ) ^ (i + 17)
    have ampNonneg : 0 ≤ amp := by unfold amp majorantRatio; positivity
    have signLe (negative : Bool) : weighted (harmonicIndex (i + 17) negative) ≤
        ENNReal.ofReal (2 * ((i : ℝ) + 19) * amp) := by
      have bound : (w (harmonicIndex (i + 17) negative) : ℝ≥0∞) ≤
          ((i + 19 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast smallWeight (i + 17) negative
      calc
        _ ≤ ((i + 19 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * amp) := mul_le_mul' bound (far i negative)
        _ = _ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg (i + 19))]
          push_cast
          congr 1
          ring
    exact (add_le_add (signLe false) (signLe true)).trans_eq (by
      have p : 0 ≤ 2 * ((i : ℝ) + 19) * amp := by positivity
      rw [← ENNReal.ofReal_add p p]
      congr 1
      unfold amp
      ring)

/-- Prove the three actual initialized rows from the pointwise (5) bounds
through mode 16 and the common `2 r_*^|n|` far envelope. -/
theorem initialMajorantRows_dom (t : ℕ) (tSmall : t ≤ 2) (lower upper : ℤ)
    (lowerMin : -323 ≤ lower) (ordered : lower ≤ upper) (upperMax : upper ≤ 323)
    (a : ℤ → ℝ≥0∞) (zero : a 0 = 0)
    (near : ∀ i < 16, ∀ negative, a (harmonicIndex (i + 1) negative) ≤
      boundRat (initialCoefficientCap lower upper (i + 1) negative))
    (far : ∀ i : ℕ, ∀ negative, a (harmonicIndex (i + 17) negative) ≤
      ENNReal.ofReal (2 * (majorantRatio : ℝ) ^ (i + 17))) :
    let rows := initialMajorantRows t lower upper
    (∀ r, foldLaurent 20 a r ≤ decodeEntry (packedSlot rows.1 r)) ∧
    (∀ r, foldLaurent 20 (fun n => (n.natAbs : ℝ≥0∞) * a n) r ≤ decodeEntry (packedSlot rows.2.1 r)) ∧
    (∀ r, foldLaurent 20 (fun n => ((n - (t : ℤ)).natAbs : ℝ≥0∞) * a n) r ≤
      decodeEntry (packedSlot rows.2.2 r)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    have result := initialWeightedRow_dom lower upper lowerMin ordered upperMax a zero near far
      (fun _ => 1) (by intro n negative; omega) r
    simpa [initialMajorantRows] using result
  · intro r
    have result := initialWeightedRow_dom lower upper lowerMin ordered upperMax a zero near far
      Int.natAbs (by intro n negative; simp [harmonicIndex_abs]) r
    simpa only [initialMajorantRows, harmonicIndex_abs] using result
  · intro r
    refine initialWeightedRow_dom lower upper lowerMin ordered upperMax a zero near far
      (fun n => (n - (t : ℤ)).natAbs) ?_ r
    intro n negative
    exact (Int.natAbs_sub_le _ _).trans (by
      simpa only [harmonicIndex_abs, Int.natAbs_natCast] using (Nat.add_le_add_left tSmall n))


private theorem acceptedAssembly (t k : ℕ) (lower upper : ℤ) (P Q D₀ D : PackedMajorantRow)
    (accepted : guardedMajorantRow t k lower upper P Q D₀ = .ok D) :
    t ≤ 2 ∧ k < 65 ∧
      (rowMass P : ℚ) ≤ (majorantScale : ℚ) * majorantPCap ∧
      (rowMass Q : ℚ) ≤ (majorantScale : ℚ) * majorantQCap ∧
      (∀ i < 10, ∀ negative, |expArgument lower upper (i + 1) negative| ≤ 4) ∧
      outerGeometricRatio < 1 ∧ assembleMajorantRow t lower upper P Q D₀ = D := by
  unfold guardedMajorantRow at accepted
  split at accepted
  next error => contradiction
  next domain =>
    split at accepted
    next error => contradiction
    next mass =>
      split at accepted
      next error => contradiction
      next range =>
        split at accepted
        next error => contradiction
        next geom =>
          have numeric := not_not.mp mass
          have rangeTrue : expArgumentsInRange lower upper = true := by
            cases h : expArgumentsInRange lower upper with
            | false => exact False.elim (range (by simp only [h, Bool.not_false]))
            | true => rfl
          have argBound (i : ℕ) (hi : i < 10) (negative : Bool) :
              |expArgument lower upper (i + 1) negative| ≤ 4 := by
            have atI := List.all_eq_true.mp rangeTrue i (List.mem_range.mpr hi)
            have both := of_decide_eq_true atI
            cases negative
            · exact both.1
            · exact both.2
          have tOK : t ≤ 2 := by
            by_contra ht
            have bad : t ≠ 1 ∧ t ≠ 2 := by omega
            exact domain (Or.inl bad)
          have kOK : k < 65 := lt_of_not_ge (fun bad => domain (Or.inr bad))
          exact ⟨tOK, kOK, numeric.1.le, numeric.2.le, argBound,
            not_not.mp geom, Except.ok.inj accepted⟩

private theorem shiftCell_within (k : ℕ) (fit : k < 65) :
    -323 ≤ shiftLower k ∧ shiftLower k ≤ shiftUpper k ∧ shiftUpper k ≤ 323 := by
  have fitInt : (k : ℤ) < 65 := by exact_mod_cast fit
  simp only [shiftUpper, shiftLower]
  exact ⟨by omega, le_min (by omega) (by omega), min_le_left _ _⟩

/-- The selected upper endpoint for positive n and the selected negative
lower endpoint for negative n are precisely the exponent factors in (11). -/
def cellHarmonicWeight (lower upper : ℤ) (H : ℕ → Bool → ℝ≥0∞) (n : ℕ)
    (negative : Bool) : ℝ≥0∞ :=
  H n negative * ENNReal.ofReal (Real.exp (expArgument lower upper n negative : ℚ))

private theorem cellWeight_far (lower upper : ℤ) (lowerMin : -323 ≤ lower) (upperMax : upper ≤ 323)
    (H : ℕ → Bool → ℝ≥0∞)
    (farTable : ∀ n ≥ 11, ∀ negative, H n negative ≤
      ENNReal.ofReal ((3000 / (n : ℝ)) * (1 / 6 : ℝ) ^ n))
    (n : ℕ) (large : 11 ≤ n) (negative : Bool) :
    cellHarmonicWeight lower upper H n negative ≤ ENNReal.ofReal ((3000 / (n : ℝ)) *
      (1 / 6 : ℝ) ^ n * Real.exp ((n : ℝ) * (323 / 1000))) := by
  have endLe : ((if negative then -lower else upper : ℤ) : ℝ) ≤ 323 := by
    cases negative
    · exact_mod_cast upperMax
    · exact_mod_cast (show -lower ≤ 323 by omega)
  have expLe : (expArgument lower upper n negative : ℝ) ≤ (n : ℝ) * (323 / 1000) := by
    simp only [expArgument, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast,
      Rat.cast_ofNat, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left endLe (Nat.cast_nonneg n)) (by norm_num)
  unfold cellHarmonicWeight
  exact (mul_le_mul' (farTable n large negative)
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr expLe))).trans_eq
    (ENNReal.ofReal_mul (by positivity)).symm

/-- The exact row emitted by the checked arithmetic controls the full
Laurent formula (11), conditional only on the source's *pointwise* inputs:
(5)'s near and far envelopes and the near/far H table. All four series
tails, the row-mass checks and the roundoff are dealt with internally. -/
theorem replayMajorantCellRow_dom (t k : ℕ) (D : PackedMajorantRow)
    (accepted : replayMajorantCellRow t k = .ok D) (a : ℤ → ℝ≥0∞) (zero : a 0 = 0)
    (near : ∀ i < 16, ∀ negative, a (harmonicIndex (i + 1) negative) ≤
      boundRat (initialCoefficientCap (shiftLower k) (shiftUpper k) (i + 1) negative))
    (far : ∀ i : ℕ, ∀ negative, a (harmonicIndex (i + 17) negative) ≤
      ENNReal.ofReal (2 * (majorantRatio : ℝ) ^ (i + 17)))
    (H : ℕ → Bool → ℝ≥0∞)
    (nearTable : ∀ i < 10, ∀ negative,
      H (i + 1) negative ≤ (coefficientMillionths t negative (i + 1) : ℝ≥0∞) / (10 ^ 6 : ℝ≥0∞))
    (farTable : ∀ n ≥ 11, ∀ negative, H n negative ≤
      ENNReal.ofReal ((3000 / (n : ℝ)) * (1 / 6 : ℝ) ^ n))
    (r : ZMod 20) :
    foldLaurent 20 (charge11 t a (cellHarmonicWeight (shiftLower k) (shiftUpper k) H)) r ≤
      decodeEntry (packedSlot D r) := by
  let lower := shiftLower k
  let upper := shiftUpper k
  let rows := initialMajorantRows t lower upper
  let P := rows.1
  let Q := rows.2.1
  let D₀ := rows.2.2
  let weight := cellHarmonicWeight lower upper H
  have good : guardedMajorantRow t k lower upper P Q D₀ = .ok D := accepted
  obtain ⟨tSmall, kFit, pMass, qMass, args, B, rowEq⟩ :=
    acceptedAssembly t k lower upper P Q D₀ D good
  obtain ⟨lo, order, hi⟩ := shiftCell_within k kFit
  obtain ⟨initP, initQ, initD⟩ := initialMajorantRows_dom t tSmall lower upper lo order hi a zero near far
  let p := foldLaurent 20 a
  let q := foldLaurent 20 (fun n => (n.natAbs : ℝ≥0∞) * a n)
  have massP := cyclicMass_le_of_packed P p initP majorantPCap pMass
  have massQ := cyclicMass_le_of_packed Q q initQ majorantQCap qMass
  have weights (i : ℕ) (fit : i < 10) (negative : Bool) :
      weight (i + 1) negative ≤ numericHarmonicWeight t lower upper (i + 1) negative :=
    numericHarmonicWeight_dom t lower upper (i + 1) negative (H (i + 1) negative)
      (nearTable i fit negative) (args i fit negative)
  rw [← rowEq]
  exact assembleMajorantRow_dom t lower upper P Q D₀ a weight initP initQ initD weights
    (logSeriesRemainder_dom q massQ)
    (fun i fit => expPowerRemainder_dom p (i + 1) (by omega) massP)
    (outerSeriesRemainder_dom p massP weight (cellWeight_far lower upper lo hi H farTable) B) B r


/-- Soundness of the actual per-cell numerical entry point. The returned
rationals bound the original mode-one and higher-mode weighted quantities
provided the analytic coefficient majorization (11) and its input envelopes
hold. No assertion about a particular analytic map is built into the code. -/
theorem replayMajorantCell_sound (t k : ℕ) (result : ℚ × ℚ)
    (accepted : replayMajorantCell t k = .ok result) (a : ℤ → ℝ≥0∞) (zero : a 0 = 0)
    (near : ∀ i < 16, ∀ negative, a (harmonicIndex (i + 1) negative) ≤
      boundRat (initialCoefficientCap (shiftLower k) (shiftUpper k) (i + 1) negative))
    (far : ∀ i : ℕ, ∀ negative, a (harmonicIndex (i + 17) negative) ≤
      ENNReal.ofReal (2 * (majorantRatio : ℝ) ^ (i + 17)))
    (H : ℕ → Bool → ℝ≥0∞)
    (nearTable : ∀ i < 10, ∀ negative,
      H (i + 1) negative ≤ (coefficientMillionths t negative (i + 1) : ℝ≥0∞) / (10 ^ 6 : ℝ≥0∞))
    (farTable : ∀ n ≥ 11, ∀ negative, H n negative ≤
      ENNReal.ofReal ((3000 / (n : ℝ)) * (1 / 6 : ℝ) ^ n))
    (coefficient : ℕ → ℝ≥0∞) {rho : ℝ≥0∞} (radius : rho ≤ boundRat majorantRatio)
    (majorizes : ∀ n : ℕ, 0 < n → coefficient n ≤
      charge11 t a (cellHarmonicWeight (shiftLower k) (shiftUpper k) H) n) :
    rho * coefficient 1 ≤ boundRat result.1 ∧
      (∑' i : ℕ, rho ^ (i + 2) * coefficient (i + 2)) ≤ boundRat result.2 := by
  cases h : replayMajorantCellRow t k with
  | error msg => simp [replayMajorantCell, h] at accepted
  | ok D =>
    have exactResult : majorantReadout D = result := by
      simpa [replayMajorantCell, h] using accepted
    rw [← exactResult]
    exact majorantReadout_sound D coefficient _ radius majorizes
      (replayMajorantCellRow_dom t k D h a zero near far H nearTable farTable)


end
end KiwiLean.R400

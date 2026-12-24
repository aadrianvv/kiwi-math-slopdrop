import KiwiLean.R411.ScoreFraction

/-! Integer evaluation of the degree seven and nine sine enclosures.
Only the coefficient product is rounded, once per factor. -/
namespace KiwiLean.R411.HighTable
open Finset
set_option autoImplicit false

def pl : Fr := 314159265358979323846 / 100000000000000000000
def pu : Fr := 314159265358979323847 / 100000000000000000000

@[simp] theorem pl_val : pl.val = piLower := by norm_num [pl,piLower]
@[simp] theorem pu_val : pu.val = piUpper := by norm_num [pu,piUpper]

def arg (n j : ℕ) : Fr := j * (pl / (2*(n:Fr)))
def lo (n j : ℕ) : Fr :=
  let x := arg n j
  (x + x^5/120) - (x^3/6 + x^7/5040)
def hi (n j : ℕ) : Fr :=
  let x := arg n j
  (x + x^5/120 + x^9/362880 + j*(pu/(2*(n:Fr)))) - (x^3/6 + x^7/5040 + x)

variable {n j k : ℕ}

@[simp] theorem arg_val (n j : ℕ) : (arg n j).val = gridLower n j := by
  simp [arg,gridLower]
@[simp] theorem lo_val (n j : ℕ) : (lo n j).val = sineLower 2 n j := by
  simp only [lo,Fr.sub,Fr.add,Fr.div,Fr.pow,arg_val,Fr.literal,sineLower]
  congr 1
  norm_num [sineSeries,Finset.sum_range_succ,Nat.factorial]
  ring

theorem hi_val (hn : 0 < n) (hj : j ≤ n) (hp : 0 < j) : (hi n j).val = sineUpper 2 n j := by
  have pos := (grid_sine_positive hn hj hp).trans_le (grid_sine_bounds hn hj 2).2
  have H : 0 < sineUpper 2 n j := by exact_mod_cast pos
  simp only [hi,Fr.sub,Fr.add,Fr.div,Fr.mul,Fr.pow,arg_val,Fr.literal,Fr.nat_val,pu_val]
  conv_rhs => rw [← max_eq_right H.le]
  congr 1
  norm_num [sineUpper,gridUpper,sineSeries,Finset.sum_range_succ,Nat.factorial]
  ring

def bottom (n j : ℕ) := lo n j / hi n (n-j+1)
def top (n j : ℕ) := hi n j / lo n (n-j+1)

theorem bottom_val (hp : 0 < j) (hj : j ≤ n) : (bottom n j).val = ratioLower 2 n j := by
  rw [bottom,Fr.div,lo_val,hi_val (by omega) (by omega) (by omega),ratioLower]
theorem top_val (hp : 0 < j) (hj : j ≤ n) : (top n j).val = ratioUpper 2 n j := by
  rw [top,Fr.div,lo_val,hi_val (by omega) hj hp,ratioUpper]

def co (n : ℕ) : ℕ → Fr
  | 0 => 1
  | j+1 => co n j * (lo n (n-j) / hi n (j+1)).down

theorem co_le (hn : 0 < n) (hk : k ≤ n) :
    (co n k).val ≤ ∏ j ∈ range k, sineLower 2 n (n-j) / sineUpper 2 n (j+1) := by
  induction k with
  | zero => simp [co]
  | succ k ih =>
    rw [co,Fr.mul,prod_range_succ]
    have b := (lo n (n-k) / hi n (k+1)).down_le
    rw [Fr.div,lo_val,hi_val hn hk (by omega)] at b
    exact mul_le_mul (ih (by omega)) b (Fr.nonneg _) ((Fr.nonneg _).trans (ih (by omega)))

def jet (n k : ℕ) : Fr :=
  (n:Fr) / (n+k : Fr) *
    (((n+k).factorial : Fr) * 2^k * k.factorial / ((↑(n-k).factorial : Fr) * (2*k).factorial))

def refPow (n k : ℕ) : Fr :=
  (co n (min k (n-k)) / jet n k)^n * (2^(n-1) * (n.factorial:Fr))^k

theorem jet_val (n k : ℕ) : (jet n k).val = dRatio n k := by simp [jet,dRatio]

theorem ref_le (hn : 0 < n) (hk : k ≤ n) :
    (refPow n k).val ≤ referencePowerFloor 2 n k := by
  have c := co_le hn ((min_le_left k (n-k)).trans hk)
  simp only [refPow,Fr.mul,Fr.pow,Fr.div,Fr.literal,Fr.nat_val,jet_val,
    referencePowerFloor,coeffFloor,sigmaRatio]
  have dp := (jet n k).nonneg
  rw [jet_val] at dp
  have zp := (co n (min k (n-k))).nonneg
  norm_num only [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg zp dp)
    (div_le_div_of_nonneg_right c dp) n) (by positivity)

#print axioms ref_le
end KiwiLean.R411.HighTable

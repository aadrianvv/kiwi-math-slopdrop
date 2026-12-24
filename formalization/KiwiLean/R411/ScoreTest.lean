import KiwiLean.R411.ScoreSine
import KiwiLean.R411.HighScores

/-! Exact tests for the endpoint witnesses used above the Chebyshev cap.
The same numerical target is used here and in the stationary comparisons. -/
namespace KiwiLean.R411.HighTable
open Spline
set_option autoImplicit false

def Fr.up (x : Fr) : Fr := ⟨x.a * 10000000 / x.b + 1,10000000,by decide⟩
theorem Fr.le_up (x : Fr) : x.val ≤ x.up.val := by
  rw [Fr.val,Fr.val,div_le_div_iff₀ x.pos_cast x.up.pos_cast]
  exact_mod_cast (Nat.lt_mul_div_succ (x.a * 10000000) x.pos).le.trans_eq (mul_comm ..)

def target (n k : ℕ) : Fr := (score n k:Fr) / 1000000000
def Reached (n k : ℕ) := ∃ f : ℝ → ℝ, Admissible n f ∧
  (score n k:ℝ)/10^9 * D n k ≤ |iteratedDeriv k f 0|

variable {n k : ℕ}

theorem reached (hn : 0 < n) (h : ∃ f : ℝ → ℝ, Admissible n f ∧
    ((target n k).val:ℝ) < |iteratedDeriv k f 0| / D n k) : Reached n k := by
  obtain ⟨f,hf,lt⟩ := h
  have pos : 0 < D n k := by unfold D; positivity
  refine ⟨f,hf,(le_div_iff₀ pos).mp ?_⟩
  norm_num [target] at lt ⊢
  exact lt.le

def rawFirst (k r : ℕ) : Fr := 1 / (1 + (1 + 1/(k:Fr)) * (1 + 1/(r:Fr)) / 2)
def first (n k : ℕ) : Bool :=
  let v := rawFirst k (n-k)
  (1/3 : Fr).le v &&
    ((target n k)^n).lt (refPow n k * ((36/25 : Fr) * (v-1/3))^n)

theorem first_ok (hk : 0 < k) (hi : k+1 < n) (h : first n k = true) : Reached n k := by
  simp only [first,Bool.and_eq_true,Fr.le_iff,Fr.lt_iff,Fr.mul,Fr.div,Fr.pow,Fr.sub,Fr.literal] at h
  obtain ⟨le,lt⟩ := h
  rw [max_eq_right (sub_nonneg.mpr le)] at lt
  norm_num only [rawFirst,Fr.add,Fr.div,Fr.mul,Fr.nat_val,Fr.literal,Nat.cast_ofNat,Nat.cast_one]
    at le lt
  have pos : 0 ≤ rationalFactor k (n-k) := mul_nonneg (by norm_num) (sub_nonneg.mpr le)
  apply reached (by omega)
  apply first_test_certificate (m := 2) hk hi pos
  exact lt.trans_le (mul_le_mul_of_nonneg_right (ref_le (by omega) (by omega)) (pow_nonneg pos n))

def fBound (n : ℕ) (p : Fr) := (1/pl) * ((278/100)/p + (23/10)/(n:Fr))
def gBound (n : ℕ) (z v : Fr) := (1/v).smaller ((n:Fr) / (pl * ((n:Fr)-1) * (z*v)))

theorem f_val (p : Fr) : (fBound n p).val = fUpper n p.val := by
  norm_num [fBound,fUpper]
theorem g_val (hn : 1 ≤ n) (z v : Fr) : (gBound n z v).val = gUpper n z.val v.val := by
  have le : 0 ≤ (n:ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast hn)
  norm_num [gBound,gUpper,Fr.sub,max_eq_right le]

def second (n k : ℕ) (z d p v : Fr) : Bool :=
  let r := bottom n k
  let s := top n (k+1)
  let u := top n k
  let c := 4*d/pl
  (0:Fr).lt z && z.le (3/2) &&
    (0:Fr).lt p && (p^2 + 3/2*z).le (2*n/pu) &&
    (0:Fr).lt v && (v^2).le z &&
    (0:Fr).lt (lo n (n-k+1)) && (0:Fr).lt (lo n (n-(k+1)+1)) &&
    d.le 1 && c.le 1 && (z*(s-r)).le (d^2 * (1+z*s)) &&
    (((target n k)^n * fBound n p ^ (n-k) * gBound n z v ^ k)^2 *
      ((1+z*u.up)^3)^n).lt ((refPow n k)^2 * (r.down * (1-c)^2)^n)

#print axioms first_ok
end KiwiLean.R411.HighTable

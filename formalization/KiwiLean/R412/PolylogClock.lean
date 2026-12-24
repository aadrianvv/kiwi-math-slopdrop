import KiwiLean.R412.PolylogBounds

/-!
# R412: the dependence of the §5 clock on the number of vertices

Constants depend only on the fixed upper bound h. Inverting the actual
small parameters leaves polynomials, with degrees one and two in the
partition count. The constants here do not depend on the input tree list.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Polylog

open Perturbation Bump.Parameters Bump.Clock

def part (h : ℕ) : ℝ := 4096 * (((h:ℝ)+1)^2)
def invE (h : ℕ) : ℝ := 100000000 * part h * (h:ℝ)^2
def invTheta (h : ℕ) : ℝ := 10000000000 * (part h)^2 * (h:ℝ)^3
def baseCost (h : ℕ) : ℝ := (100000000 * part h)^12
def scale (h : ℕ) : ℝ := baseCost h * (24000000000000 * (part h)^3 * (h:ℝ)^3)
def bump (h : ℕ) : ℝ :=
  max ((part h)^5 * 600 * baseCost h * invTheta h) ((part h)^2 * 4 * scale h)

variable {n h M : ℕ}

lemma width_bound {b : ℕ} (hb : b ≤ h) :
    Bound n (partitionCount b n) (part h) 1 := by
  have hh := (Bound.fixed n (by norm_num : (0:ℝ) ≤ 4096)).mul
    ((((Bound.nat n hb).add (Bound.fixed n zero_le_one)).pow 2).mul (Bound.level n))
  simpa only [partitionCount,part,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,
    Nat.cast_ofNat,mul_one] using hh

variable {b : ℝ} (hm : Bound n M (part h) 1) (hb : Bound n b h 0)

include hm hb in
lemma invE_bound : Bound n (lam M b/(10*b))⁻¹ (invE h) 1 := by
  refine (((Bound.fixed n (by norm_num : (0:ℝ) ≤ 100000000)).mul hm).mul (hb.pow 2)).change ?_
  simp only [lam,alpha,div_eq_mul_inv,mul_inv_rev,inv_inv,one_mul]
  ring

include hm hb in
lemma invTheta_bound : Bound n (theta M b)⁻¹ (invTheta h) 2 := by
  refine (((Bound.fixed n (by norm_num : (0:ℝ) ≤ 10000000000)).mul
    (hm.pow 2)).mul (hb.pow 3)).change ?_
  simp only [theta,lam,alpha,div_eq_mul_inv,mul_inv_rev,inv_inv,one_mul]
  ring

include hm in
lemma radix_bound : Bound n (radix M) (baseCost h) 12 :=
  ((Bound.fixed n (by norm_num : (0:ℝ) ≤ 100000000)).mul hm).pow 12

include hm hb in
lemma scale_bound : Bound n (scaleCost M b) (scale h) 15 :=
  (radix_bound hm).mul (((Bound.fixed n (by norm_num : (0:ℝ) ≤ 24000000000000)).mul
    (hm.pow 3)).mul (hb.pow 3))

include hm hb in
lemma bump_bound (hn : 2 ≤ n) : Bound n (bumpCost M b) (bump h) 19 := by
  have large := ((hm.pow 2).mul (Bound.fixed n (by norm_num : (0:ℝ) ≤ 4))).mul
    (scale_bound hm hb)
  have small := (((hm.pow 5).mul (Bound.fixed n (by norm_num : (0:ℝ) ≤ 600))).mul
    (radix_bound hm)).div (invTheta_bound hm hb)
  exact small.sup (large.raise hn (show 17 ≤ 19 by decide))

#print axioms bump_bound
end KiwiLean.R412.Routing.Polylog

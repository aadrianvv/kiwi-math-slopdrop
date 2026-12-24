import KiwiLean.R412.ClockBumpBound
import KiwiLean.R412.ChartTest

/-!
# R412: the exact rational deterministic overload threshold

The parameters are vertex, edge, auxiliary and test counts and
the stated clock constants. No claimed numerical concentration
bound or rounded-up threshold is supplied at run time.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Perturbation.Exact
open Bump Bump.Parameters

def scalePrice (M : ℕ) (b : ℚ) : ℚ :=
  (100000000*M:ℚ)^12 * (24000000000000 * (M:ℚ)^3 * b^3)

def bumpPrice (M : ℕ) (b : ℚ) : ℚ :=
  let α := 1/(100*M:ℚ)
  let θ := (α/(100000*b))/(1000*b^2*M)
  max ((M:ℚ)^5 * 600 * (100000000*M:ℚ)^12 / θ) ((M:ℚ)^2 * 4 * scalePrice M b)

def density (M N edges : ℕ) (b Δ : ℚ) :=
  let ε := (1/(100*M:ℚ)/(100000*b))/(10*b)
  let c := 1000000*Δ
  let p := ((edges*2:ℕ):ℚ)*(18000000*c*b/ε)
  let w := (((N+1)*(edges*2):ℕ):ℚ)*(200/ε)
  w+(2*c*b+200*Δ)*max (20*scalePrice M b) (((N:ℚ)+1)*(p + bumpPrice M b))

def ampScale (Δ : ℚ) (M : ℕ) := 10*(1000000*Δ)*M

def limit (M N edges l tests points extra : ℕ) (b Δ K : ℚ) : ℚ :=
  let t := ampScale Δ M
  let α := (M:ℚ)*(100*b^2*(1+t))
  4 * (((Nat.log 4 (2*tests*points)+1:ℕ):ℚ)+extra) * ((1+80*α*l)*(density M N edges b Δ*K))

@[simp] theorem scalePrice_eq (M : ℕ) (b : ℚ) :
    (scalePrice M b:ℝ) = Clock.scaleCost M b := by
  simp [scalePrice,Clock.scaleCost,radix]

@[simp] theorem bumpPrice_eq (M : ℕ) (b : ℚ) :
    (bumpPrice M b:ℝ) = Clock.bumpCost M b := by
  simp [bumpPrice,Clock.bumpCost,theta,lam,alpha,radix]

theorem limit_eq (M N edges l tests points extra : ℕ) (b Δ K : ℚ) :
    (limit M N edges l tests points extra b Δ K:ℝ) =
    4 * Tuples.budget (M * separationFactor b (ampScale Δ M))
      ((density M N edges b Δ:ℝ)*K) l tests points extra := by
  simp only [limit,Tuples.budget,Tuples.depth,separationFactor,Rat.cast_mul,Rat.cast_add,
    Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast]
  rw [mul_assoc]

#print axioms bumpPrice_eq
#print axioms limit_eq
end KiwiLean.R412.Perturbation.Exact

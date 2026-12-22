import KiwiLean.S0002.JacobiModes
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! S0002: integer numerator in the Laurent grid certificate.

The Laurent arithmetic uses coefficients x+yJ, J²=-e, with common
positive denominator M. A positive-frequency amplitude pair has
squared norm 4(x²+ey²)/M². The derivative polynomial additionally has
scale √(de). This module checks the exact cleared Fourier weights on
all the used frequencies, and proves that the weighted integer
numerator from the manuscript's verifier is precisely W M² times the
normalized second-variation expression for any such coefficient data.
It neither identifies the coefficient data of the perturbation nor
asserts that the grid numerator inequalities hold.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0002.Laurent
open Jacobi BigOperators

def W : ℤ := 4*12*20*28*36*44

def weight (m : ℕ) : ℤ :=
  if m%4 = 0 then 3*(m:ℤ)^2*W/2 else
    if m%4 = 1 then -((m:ℤ)-1)*(W/(2*((m:ℤ)+1))) else
      if m%4 = 2 then (4-(m:ℤ)^2)*W/2 else -((m:ℤ)+1)*(W/(2*((m:ℤ)-1)))

theorem weight_exact (m : ℕ) (hl : 3 ≤ m) (hu : m ≤ 24) :
    (weight m:ℝ) = (W:ℝ) * (if m%2=0 then evenWeight m else oddWeight m) := by
  interval_cases m <;> norm_num [weight,W,evenWeight,oddWeight]

/-- Cylinder amplitude associated with x+yJ (J=i*√e). -/
def amp (e M : ℝ) (xy : ℤ × ℤ) : Amplitude :=
  (2*(xy.1:ℝ)/M,-2*Real.sqrt e*(xy.2:ℝ)/M)

def scaledAmp (d e M : ℝ) (xy : ℤ × ℤ) : Amplitude :=
  scale (Real.sqrt (d*e)) (amp e M xy)

theorem amp_norm (e M : ℝ) (he : 0 ≤ e) (hM : M ≠ 0) (xy : ℤ × ℤ) :
    normSq (amp e M xy) = 4*((xy.1:ℝ)^2+e*(xy.2:ℝ)^2)/M^2 := by
  rw [amp,normSq]
  simp only
  field_simp
  ring_nf
  rw [Real.sq_sqrt he]
  ring

theorem scale_norm (t : ℝ) (a : Amplitude) : normSq (scale t a) = t^2 * normSq a := by
  unfold normSq scale
  simp only
  ring

theorem scaledAmp_norm (d e M : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e) (hM : M ≠ 0) (xy : ℤ × ℤ) :
    normSq (scaledAmp d e M xy) = d*e * (4*((xy.1:ℝ)^2+e*(xy.2:ℝ)^2)/M^2) := by
  rw [scaledAmp,scale_norm,Real.sq_sqrt (mul_nonneg hd he),amp_norm e M he hM]

/-- The selected numerator, exactly as in the Laurent verifier. -/
def term (d e : ℤ) (F A : ℕ → ℤ × ℤ) (m : ℕ) : ℤ :=
  let xy := if m%2=0 then F m else A m
  4*(xy.1^2+e*xy.2^2)*weight m*(if m%2=0 then 1 else d*e)

def numerator (d e : ℤ) (F A : ℕ → ℤ × ℤ) : ℤ := ∑ m ∈ Finset.Icc 3 24, term d e F A m

theorem term_exact (d e M : ℤ) (hd : 0 ≤ d) (he : 0 ≤ e) (hM : M ≠ 0)
    (F A : ℕ → ℤ × ℤ) (m : ℕ) (hl : 3 ≤ m) (hu : m ≤ 24) :
    (term d e F A m : ℝ) = (W:ℝ)*(M:ℝ)^2 *
      (if m%2=0 then evenWeight m * normSq (amp e M (F m))
        else oddWeight m * normSq (scaledAmp d e M (A m))) := by
  have hd' : (0:ℝ) ≤ d := by exact_mod_cast hd
  have he' : (0:ℝ) ≤ e := by exact_mod_cast he
  have hM' : (M:ℝ) ≠ 0 := by exact_mod_cast hM
  have hw := weight_exact m hl hu
  by_cases hm : m%2=0
  · simp [hm] at hw ⊢
    rw [term,ite_eq_left hm,ite_eq_left hm]
    push_cast
    rw [hw,amp_norm _ _ he' hM']
    field_simp
  · simp only [hm,ite_false] at hw ⊢
    rw [term,ite_eq_right hm,ite_eq_right hm]
    push_cast
    rw [hw,scaledAmp_norm _ _ _ hd' he' hM']
    field_simp

/-- Summing the exact term identities proves the integer clearance without
assuming any of the desired grid inequalities. -/
theorem numerator_exact (d e M : ℤ) (hd : 0 ≤ d) (he : 0 ≤ e) (hM : M ≠ 0)
    (F A : ℕ → ℤ × ℤ) :
    (numerator d e F A : ℝ) = (W:ℝ)*(M:ℝ)^2 *
      reduced (Finset.Icc 3 24) (fun m => amp e M (F m)) (fun m => scaledAmp d e M (A m)) := by
  unfold numerator reduced
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  exact term_exact d e M hd he hM F A m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2

/-- Thus the two integer comparisons imply the claimed exact rational
bounds at a single grid point, once its coefficients have been computed. -/
theorem grid_point_bounds (d e M : ℤ) (hd : 0 ≤ d) (he : 0 ≤ e) (hM : M ≠ 0)
    (F A : ℕ → ℤ × ℤ) (hlo : W*M^2 < 4*numerator d e F A)
    (hhi : 2*numerator d e F A < 3*W*M^2) :
    1/4 < reduced (Finset.Icc 3 24) (fun m => amp e M (F m)) (fun m => scaledAmp d e M (A m)) ∧
      reduced (Finset.Icc 3 24) (fun m => amp e M (F m)) (fun m => scaledAmp d e M (A m)) < 3/2 := by
  have hM' : (M:ℝ) ≠ 0 := by exact_mod_cast hM
  have hw : (0:ℝ) < (W:ℝ)*(M:ℝ)^2 := by norm_num [W]; positivity
  have hl : (W:ℝ)*(M:ℝ)^2 < 4*(numerator d e F A:ℝ) := by exact_mod_cast hlo
  have hu : 2*(numerator d e F A:ℝ) < 3*(W:ℝ)*(M:ℝ)^2 := by exact_mod_cast hhi
  rw [numerator_exact d e M hd he hM F A] at hl hu
  constructor
  · apply lt_of_mul_lt_mul_left _ hw.le
    linarith
  · apply lt_of_mul_lt_mul_left _ hw.le
    linarith

#print axioms weight_exact
#print axioms numerator_exact
#print axioms grid_point_bounds
end KiwiLean.S0002.Laurent
end

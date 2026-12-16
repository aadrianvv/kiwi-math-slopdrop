import KiwiLean.R552.BlockComparison
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! # Evaluation and differentiation of the actual matching polynomial

This is the coefficient-to-generating-function part of the occupancy
comparison. The use of a finite range is legitimate because a matching
saturates exactly two vertices per edge.
-/

set_option autoImplicit false

open Set Finset SimpleGraph
open scoped BigOperators Polynomial
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

abbrev matchLimit (V : Type*) [Fintype V] : ℕ := Fintype.card V / 2

def realMatchingPolynomial : ℝ[X] :=
  ∑ t ∈ range (matchLimit V+1), Polynomial.monomial t (matchingCount G t : ℝ)

def matchValue (x : ℝ) : ℝ := (realMatchingPolynomial G).eval x

def matchDerivative (x : ℝ) : ℝ := (realMatchingPolynomial G).derivative.eval x

theorem realMatchingPolynomial_eq_map :
    realMatchingPolynomial G = (matchingPolynomial G).map (Nat.castRingHom ℝ) := by
  classical
  simp only [realMatchingPolynomial,matchingPolynomial, Polynomial.map_sum,Polynomial.map_monomial]
  rfl

theorem matchValue_sum (x : ℝ) :
    matchValue G x = ∑ t ∈ range (matchLimit V+1), x^t * (matchingCount G t : ℝ) := by
  simp only [matchValue,realMatchingPolynomial,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem matchValue_pos {x : ℝ} (hx : 0 ≤ x) : 0 < matchValue G x := by
  rw [matchValue_sum]
  have h : (1:ℝ) ≤ ∑ t ∈ range (matchLimit V+1), x^t * (matchingCount G t : ℝ) := by
    simpa using (Finset.single_le_sum (f := fun t => x^t * (matchingCount G t : ℝ))
      (s := range (matchLimit V+1)) (fun t _ => mul_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.zero_lt_succ (matchLimit V))))
  exact zero_lt_one.trans_le h

variable [DecidableEq V]

theorem matchDerivative_sum (x : ℝ) :
    matchDerivative G x = ∑ t ∈ range (matchLimit V+1),
      x^t * ((t:ℝ)+1) * (matchingCount G (t+1) : ℝ) := by
  rw [matchDerivative,realMatchingPolynomial,Polynomial.derivative_sum,Polynomial.eval_finsetSum,
    Finset.sum_range_succ']
  simp only [Polynomial.derivative_monomial_succ,Polynomial.eval_monomial,
    Polynomial.monomial_zero_left,Polynomial.derivative_C,Polynomial.eval_zero,add_zero]
  have hz : matchingCount G (matchLimit V+1) = 0 :=
    matchingCount_eq_zero_of_card_lt _ (by simp only [matchLimit]; omega)
  rw [Finset.sum_range_succ,hz,Nat.cast_zero,mul_zero,add_zero]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [DecidableRel G.Adj]

def weightedStatistic (x : ℝ) (F : ℕ → ℝ) : ℝ :=
  ∑ t ∈ range (matchLimit V+1), x^t * deletionStatistic G t F

private theorem statistic_noLarge {t : ℕ} (ht : matchLimit V < t) (F : ℕ → ℝ) :
    deletionStatistic G t F = 0 := by
  have I : IsEmpty (SizedMatching G t) := ⟨fun M => by
    have hh := free_card_add M.2.1
    rw [M.2.2] at hh
    dsimp only [matchLimit] at ht
    omega⟩
  simp [deletionStatistic]

private theorem convolution_shift (x : ℝ) (A : ℕ → ℝ) (n : ℕ)
    (h0 : A 0 = 0) (hn : A (n+1) = 0) :
    (∑ t ∈ range (n+1), x^t * A t) = x * ∑ t ∈ range (n+1), x^t * A (t+1) := by
  conv_lhs => rw [Finset.sum_range_succ',h0,mul_zero,add_zero]
  rw [Finset.sum_range_succ,hn,mul_zero,add_zero,Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [pow_succ',mul_assoc]

theorem weightedStatistic_degree (x : ℝ) :
    weightedStatistic G x (fun r => (r:ℝ)) = 2 * matchDerivative G x := by
  rw [weightedStatistic,matchDerivative_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [deletionStatistic_degree]; ring

theorem weightedStatistic_const_one (x : ℝ) :
    weightedStatistic G x (fun _ => 1) =
      (Fintype.card V : ℝ) * matchValue G x - 2 * x * matchDerivative G x := by
  have hs : x * matchDerivative G x =
      ∑ t ∈ range (matchLimit V+1), x^t * ((t:ℝ) * matchingCount G t) := by
    rw [matchDerivative_sum, convolution_shift x (fun t => (t:ℝ) * matchingCount G t) (matchLimit V)
      (by simp) (by rw [matchingCount_eq_zero_of_card_lt _ (by simp only [matchLimit]; omega)]; simp)]
    apply congrArg (x * ·)
    exact Finset.sum_congr rfl fun t _ => by push_cast; ring
  rw [weightedStatistic,matchValue_sum,mul_assoc (2:ℝ) x,hs,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have h : 2*t ≤ Fintype.card V := by
    simp only [Finset.mem_range,matchLimit] at ht
    omega
  rw [deletionStatistic_const,Nat.cast_sub h,Nat.cast_mul,mul_one]
  push_cast
  ring

/-- Linear combinations of pointwise tests can be translated
into linear combinations of tilted matching statistics. -/
theorem weightedStatistic_lin (x a b : ℝ) (F H : ℕ → ℝ) :
    weightedStatistic G x (fun r => a * F r + b * H r) =
      a * weightedStatistic G x F + b * weightedStatistic G x H := by
  have hm (F : ℕ → ℝ) (a : ℝ) :
      weightedStatistic G x (fun r => a * F r) = a * weightedStatistic G x F := by
    simp only [weightedStatistic,deletionStatistic,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun M _ =>
      Finset.sum_congr rfl fun u _ => ?_
    ring
  have he : weightedStatistic G x (fun r => a * F r + b * H r) =
      weightedStatistic G x (fun r => a * F r) + weightedStatistic G x (fun r => b * H r) := by
    simp only [weightedStatistic,deletionStatistic, Finset.sum_add_distrib, mul_add]
  rw [he, hm, hm]

theorem weightedStatistic_congr {d : ℕ} (hr : G.IsRegularOfDegree d) {x : ℝ}
    {F H : ℕ → ℝ} (hh : ∀ r ≤ d, F r = H r) :
    weightedStatistic G x F = weightedStatistic G x H := by
  unfold weightedStatistic deletionStatistic
  refine Finset.sum_congr rfl fun t _ => congrArg (x^t * ·) ?_
  refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun u _ => ?_
  exact hh _ ((freeDegree_le G M.1 u).trans_eq (hr.degree_eq u))

/-- The nonnegative generating-function slack, prior to the choice
of a special test. -/
theorem weightedLeftShift {d : ℕ} (hr : G.IsRegularOfDegree d) (x : ℝ) (h : ℕ → ℝ) :
    weightedStatistic G x (fun r => ((d:ℝ) - r) * h r) =
      x * ∑ t ∈ range (matchLimit V+1), x^t *
        deletionStatistic G (t+1) (fun r => ((d:ℝ) - r) * h r) := by
  let L (r : ℕ) := ((d:ℝ) - r) * h r
  have h₀ : deletionStatistic G 0 L = 0 := by
    simp only [deletionStatistic]
    apply Finset.sum_eq_zero
    intro M _
    have hM : M.1 = ∅ := Finset.card_eq_zero.mp M.2.2
    simp [hM,freeDegree_empty,hr.degree_eq,L]
  exact convolution_shift x (fun t => deletionStatistic G t L) (matchLimit V)
    h₀ (statistic_noLarge G (Nat.lt_succ_self _) L)

theorem weighted_deletion {d : ℕ} (hr : G.IsRegularOfDegree d)
    {x : ℝ} (hx : 0 ≤ x) (h : ℕ → ℝ) (hh : Antitone h) :
    x * weightedStatistic G x (fun r => (r:ℝ) * (↑(r - 1) : ℝ) * h (r-1)) ≤
      weightedStatistic G x (fun r => ((d:ℝ) - r) * h r) := by
  let L (r : ℕ) := ((d:ℝ) - r) * h r
  let R (r : ℕ) := (r:ℝ) * (↑(r-1) : ℝ) * h (r-1)
  have h₀ : deletionStatistic G 0 L = 0 := by
    simp only [deletionStatistic]
    apply Finset.sum_eq_zero
    intro M _
    have hM : M.1 = ∅ := Finset.card_eq_zero.mp M.2.2
    simp [hM,freeDegree_empty,hr.degree_eq,L]
  have he := convolution_shift x (fun t => deletionStatistic G t L) (matchLimit V)
    h₀ (statistic_noLarge G (Nat.lt_succ_self _) L)
  change x * (∑ t ∈ range (matchLimit V+1), x^t * deletionStatistic G t R) ≤
    ∑ t ∈ range (matchLimit V+1), x^t * deletionStatistic G t L
  rw [he]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) hx
  exact mul_le_mul_of_nonneg_left (deletionStatistic_antitone G hr h hh) (pow_nonneg hx _)

theorem weighted_deletion_block (q d : ℕ) (x : ℝ) (h : ℕ → ℝ) :
    x * weightedStatistic (blockGraph q d) x
      (fun r => (r:ℝ) * (↑(r - 1) : ℝ) * h (r-1)) =
      weightedStatistic (blockGraph q d) x (fun r => ((d:ℝ) - r) * h r) := by
  let H := blockGraph q d
  let L (r : ℕ) := ((d:ℝ) - r) * h r
  let R (r : ℕ) := (r:ℝ) * (↑(r-1) : ℝ) * h (r-1)
  have hr := blockGraph_regular q d
  have h₀ : deletionStatistic H 0 L = 0 := by
    simp only [deletionStatistic]
    apply Finset.sum_eq_zero
    intro M _
    have hM : M.1 = ∅ := Finset.card_eq_zero.mp M.2.2
    simp [hM,freeDegree_empty,show ∀ u, H.degree u = d from hr.degree_eq,L]
  have he := convolution_shift x (fun t => deletionStatistic H t L) (matchLimit (BlockVertices q d))
    h₀ (statistic_noLarge H (Nat.lt_succ_self _) L)
  change x * (∑ t ∈ range (matchLimit (BlockVertices q d)+1), x^t * deletionStatistic H t R) =
    ∑ t ∈ range (matchLimit (BlockVertices q d)+1), x^t * deletionStatistic H t L
  rw [he]
  refine congrArg (x * ·) (Finset.sum_congr rfl fun t _ => ?_)
  exact congrArg (x^t * ·) (deletionStatistic_blockGraph q d t h).symm

end KiwiLean.R552

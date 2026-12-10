import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Ring

/-! Wave 50.3. Coefficient-to-polynomial bridge for the Xu–Yan eight-square
certificate. The right-preconditioned residual has a fixed point on the real cube
by the row bounds checked in replay/wave50_3.py. -/
namespace KiwiLean.Wave50_3
open Finset
abbrev Cell := Fin 4 × Fin 4
abbrev Pair := {p : Cell // p.1 ≤ p.2}
abbrev Key := Pair × Pair

def sorted (a b : Fin 4) : Pair := ⟨(min a b, max a b), (min_le_left ..).trans (le_max_left ..)⟩
def key (p : Cell × Cell) : Key :=
  (sorted p.1.1 p.2.1, sorted p.1.2 p.2.2)

variable {R : Type*} [CommRing R]

def monomial (x y : Fin 4 → R) (k : Key) : R :=
  x k.1.val.1 * x k.1.val.2 * (y k.2.val.1 * y k.2.val.2)

-- Equation (41), in the basis indexed by i ≤ k and j ≤ l.
def targetCoeff (k : Key) : ℕ :=
  (if k.1.val.1 = k.1.val.2 ∧ k.2.val.1 = k.2.val.2 then 1 else 0) +
  (if ([k.1.val.1, k.1.val.2, k.2.val.1, k.2.val.2]).Nodup then 2 else 0)

def target (x y : Fin 4 → R) : R := ∑ k : Key, (targetCoeff k : R) * monomial x y k

def bilinear (a : Cell → R) (x y : Fin 4 → R) : R :=
  ∑ c, a c * (x c.1 * y c.2)

def coefficient (a : Fin 8 → Cell → R) (k : Key) : R :=
  ∑ t, ∑ p ∈ univ.filter (fun p => key p = k), a t p.1 * a t p.2

private theorem sorted_mul (x : Fin 4 → R) (i j : Fin 4) :
    x (sorted i j).val.1 * x (sorted i j).val.2 = x i * x j := by
  rcases le_total i j with h | h
  · simp [sorted, min_eq_left h, max_eq_right h]
  · simp [sorted, min_eq_right h, max_eq_left h, mul_comm]

private theorem expanded (a : Cell → R) (x y : Fin 4 → R) :
    bilinear a x y ^ 2 = ∑ p : Cell × Cell, a p.1 * a p.2 * monomial x y (key p) := by
  rw [bilinear, pow_two, sum_mul_sum, Fintype.sum_prod_type (fun p : Cell × Cell => a p.1 * a p.2 * monomial x y (key p))]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  simp only [monomial, key]
  rw [sorted_mul, sorted_mul]
  ring

theorem eight_squares_of_coefficients (a : Fin 8 → Cell → R)
    (h : ∀ k, coefficient a k = (targetCoeff k : R)) (x y : Fin 4 → R) :
    target x y = ∑ t, bilinear (a t) x y ^ 2 := by
  classical
  simp only [target, ← h, coefficient, sum_mul, expanded]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  have split := sum_fiberwise_eq_sum_filter (univ : Finset (Cell × Cell))
    (univ : Finset Key) key (fun p => a t p.1 * a t p.2 * monomial x y (key p))
  simp at split
  rw [← split]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2]

private theorem row_bound {ι : Type*} [Fintype ι] (a v : ι → ℝ) (d : ℝ)
    (hv : ∀ i, |v i| ≤ d) : |∑ i, a i * v i| ≤ (∑ i, |a i|) * d := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun i _ => (abs_mul ..).le.trans (mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _))

private noncomputable abbrev radius : ℝ := 1 / 10000000
private abbrev V := Key → ℝ
private abbrev Cube := Metric.closedBall (0 : V) radius

private theorem coord {w : V} (hw : w ∈ Cube) (i : Key) : |w i| ≤ radius := by
  have h := (dist_pi_le_iff (by norm_num : 0 ≤ radius)).mp (Metric.mem_closedBall.mp hw) i
  simpa [Real.dist_eq] using h

private theorem quad_diff {u v : V} (hu : u ∈ Cube) (hv : v ∈ Cube) (p : Key × Key) :
    |u p.1 * u p.2 - v p.1 * v p.2| ≤ 2 * radius * dist u v := by
  have diff (i : Key) : |u i - v i| ≤ dist u v := by
    simpa [Real.dist_eq] using dist_le_pi_dist u v i
  rw [show u p.1*u p.2-v p.1*v p.2 =
    u p.1*(u p.2-v p.2)+(u p.1-v p.1)*v p.2 by ring]
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul]
  have h₁ := mul_le_mul (coord hu p.1) (diff p.2) (abs_nonneg _) (by norm_num : 0 ≤ radius)
  have h₂ := mul_le_mul (diff p.1) (coord hv p.2) (abs_nonneg _) dist_nonneg
  linarith

noncomputable abbrev Poly := MvPolynomial Key ℝ

set_option maxRecDepth 4096 in
/-- All premises are finite coefficient identities or rationally replayable
bounds. The polynomial entries encode the eight forms in displaced coordinates.
The residual uses the approximate inverse on the input side. -/
theorem eight_real_squares_of_certificate
    (a : Fin 8 → Cell → Poly) (b : V) (l : Key → V) (q : Key → Key × Key → ℝ)
    (hid : ∀ k, MvPolynomial.X k - (coefficient a k - (targetCoeff k : Poly)) =
      MvPolynomial.C (b k) +
      (∑ i, MvPolynomial.C (l k i) * MvPolynomial.X i) +
      ∑ p : Key × Key, MvPolynomial.C (q k p) * (MvPolynomial.X p.1 * MvPolynomial.X p.2))
    (hb : ∀ k, |b k| ≤ 1 / 10^12)
    (hl : ∀ k, ∑ i, |l k i| ≤ 1 / 10^10)
    (hq : ∀ k, ∑ p, |q k p| ≤ 65000) :
    ∃ z : Fin 8 → Cell → ℝ, ∀ x y, target x y = ∑ t, bilinear (z t) x y ^ 2 := by
  classical
  let f (w : V) (k : Key) := b k + (∑ i, l k i * w i) +
    ∑ p : Key × Key, q k p * (w p.1 * w p.2)
  have diff {u v : V} (hu : u ∈ Cube) (hv : v ∈ Cube) : dist (f u) (f v) ≤ (1/2 : ℝ) * dist u v := by
    apply (dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)).mpr
    intro k
    rw [Real.dist_eq]
    change |(b k + _ + _) - (b k + _ + _)| ≤ _
    rw [show f u k - f v k =
      (∑ i, l k i * (u i-v i)) + ∑ p : Key × Key, q k p * (u p.1*u p.2-v p.1*v p.2) by
        simp only [f, mul_sub, sum_sub_distrib]; ring]
    refine (abs_add_le ..).trans ?_
    have h₁ := row_bound (l k) (fun i => u i-v i) (dist u v) (fun i => by
      simpa [Real.dist_eq] using dist_le_pi_dist u v i)
    have h₂ := row_bound (q k) _ _ (quad_diff hu hv)
    have h₃ := mul_le_mul_of_nonneg_right (hl k) (dist_nonneg : 0 ≤ dist u v)
    have h₄ := mul_le_mul_of_nonneg_right (hq k) (show 0 ≤ 2*radius*dist u v by positivity)
    have leftBound := h₁.trans h₃
    have rightBound := h₂.trans h₄
    unfold radius at rightBound
    linarith [dist_nonneg (x := u) (y := v)]
  have zero_mem : (0 : V) ∈ Cube := Metric.mem_closedBall.mpr (by simp)
  have center : dist (f 0) 0 ≤ 1 / 10^12 := by
    apply (dist_pi_le_iff (by norm_num)).mpr
    intro k
    simpa [f, Real.dist_eq] using hb k
  have maps : Set.MapsTo f Cube Cube := by
    intro w hw
    apply Metric.mem_closedBall.mpr
    have d := diff hw zero_mem
    have bound := Metric.mem_closedBall.mp hw
    unfold radius at bound ⊢
    linarith [dist_triangle (f w) (f 0) 0]
  have ctr : ContractingWith (1/2 : NNReal) (maps.restrict f Cube Cube) := by
    constructor
    · norm_num
    · apply LipschitzWith.of_dist_le_mul
      intro u v
      change dist (f u.val) (f v.val) ≤ ((1/2 : NNReal) : ℝ) * dist u.val v.val
      simpa using diff u.property v.property
  obtain ⟨w, _, fixed, _⟩ := ContractingWith.exists_fixedPoint' (f := f) (s := Cube) Metric.isClosed_closedBall.isComplete
    maps ctr zero_mem (edist_ne_top _ _)
  let z t c := MvPolynomial.eval w (a t c)
  refine ⟨z, eight_squares_of_coefficients z (fun k => ?_)⟩
  have h := congrArg (MvPolynomial.eval w) (hid k)
  simp only [map_sub, map_natCast, map_add, map_sum, map_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_C, coefficient] at h
  have hw : f w k = w k := congrFun fixed.eq k
  change w k - (coefficient z k - _) = f w k at h
  linarith

#print axioms eight_squares_of_coefficients
#print axioms eight_real_squares_of_certificate
end KiwiLean.Wave50_3

import KiwiLean.R411.CollarSum
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Algebra.Polynomial.Splits

/-! # A logarithmic derivative barrier with multiplicities

Index the multiset of roots by any finite list. All inequalities are
independent of this enumeration. One weighted square inequality gives
the barrier step, without sorting the reciprocal distances.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Polynomial Finset Filter
open scoped Topology

abbrev indices (p : ℝ[X]) := Fin p.roots.toList.length
def root (p : ℝ[X]) (i : indices p) := p.roots.toList.get i
def phi (p : ℝ[X]) (x : ℝ) := ∑ i, 1/(root p i-x)
def second (p : ℝ[X]) (x : ℝ) := ∑ i, (1/(root p i-x))^2

variable {p : ℝ[X]} {x h : ℝ}

theorem roots_sum (p : ℝ[X]) (f : ℝ → ℝ) :
    (p.roots.map f).sum = ∑ i, f (root p i) := by
  let l := p.roots.toList
  have he : p.roots = (l : Multiset ℝ) := by simp [l]
  conv => lhs; rw [he,Multiset.map_coe,Multiset.sum_coe,←List.ofFn_get l,List.map_ofFn,List.sum_ofFn]
  rfl

theorem roots_prod (p : ℝ[X]) (f : ℝ → ℝ) :
    (p.roots.map f).prod = ∏ i, f (root p i) := by
  let l := p.roots.toList
  have he : p.roots = (l : Multiset ℝ) := by simp [l]
  conv => lhs; rw [he,Multiset.map_coe,Multiset.prod_coe,←List.ofFn_get l,List.map_ofFn,List.prod_ofFn]
  rfl

theorem root_eval (hp : p ≠ 0) (i : indices p) : p.eval (root p i) = 0 := by
  apply (Polynomial.mem_roots hp).mp
  have hh := List.get_mem p.roots.toList i
  exact (Multiset.mem_toList.mp hh)

theorem left_nonzero (hp : p ≠ 0) (hs : p.Splits) (hx : ∀ i, x < root p i) :
    p.eval x ≠ 0 := by
  rw [hs.eval_eq_prod_roots,roots_prod]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp)
    (prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hx i).ne)

theorem split_derivative (hs : p.Splits) : p.derivative.Splits := by
  have h := p.card_roots_le_derivative
  rw [splits_iff_card_roots] at hs ⊢
  refine le_antisymm (card_roots' _) ?_
  rw [natDegree_derivative]
  omega

theorem logderiv (hs : p.Splits) (hx : p.eval x ≠ 0) :
    p.derivative.eval x = -(p.eval x * phi p x) := by
  rw [hs.eval_derivative_eq_eval_mul_sum hx,roots_sum,phi,←mul_neg,←sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [←div_neg,neg_sub]

theorem phi_deriv (hx : ∀ i, x < root p i) :
    HasDerivAt (phi p) (second p x) x := by
  refine HasDerivAt.fun_sum (A := fun i y => 1/(root p i-y)) (fun i _ => ?_)
  have hh := ((hasDerivAt_id' x).const_sub (root p i)).inv (sub_pos.mpr (hx i)).ne'
  simp only [one_div,inv_pow,neg_neg,Pi.inv_def] at hh ⊢
  exact hh

theorem second_identity (hp : p ≠ 0) (hs : p.Splits) (hx : ∀ i, x < root p i) :
    p.derivative.derivative.eval x =
      -(p.derivative.eval x * phi p x + p.eval x * second p x) := by
  have he := ((p.hasDerivAt x).mul (phi_deriv hx)).neg
  have hz := left_nonzero hp hs hx
  have hh : ∀ᶠ t in 𝓝 x, p.eval t ≠ 0 := (p.hasDerivAt x).continuousAt.eventually_ne hz
  exact (p.derivative.hasDerivAt x).unique (he.congr_of_eventuallyEq
    (hh.mono fun _ ht => logderiv hs ht))

theorem phi_pos (hs : p.Splits) (hd : 0 < p.natDegree) (hx : ∀ i, x < root p i) :
    0 < phi p x := by
  have hn : 0 < p.roots.toList.length := by simpa [hs.natDegree_eq_card_roots] using hd
  exact sum_pos (fun i _ => one_div_pos.mpr (sub_pos.mpr (hx i)))
    ⟨⟨0,hn⟩,mem_univ _⟩

theorem advance (hx : ∀ i, x < root p i) (hh : 0 < h) (hl : h * phi p x < 1) :
    ∀ i, x+h < root p i := by
  intro i
  have he : 1/(root p i-x) ≤ phi p x := single_le_sum
    (f := fun i => 1/(root p i-x)) (fun j _ => (one_div_pos.mpr (sub_pos.mpr (hx j))).le)
    (mem_univ i)
  have hc := (mul_le_mul_of_nonneg_left he hh.le).trans_lt hl
  rw [←mul_div_assoc,mul_one,div_lt_one (sub_pos.mpr (hx i))] at hc
  linarith

private theorem weighted_square (u v t : ℝ) (hu : 0 < u) (hv : 0 < v) :
    2*t*(1/v) ≤ (1/u)*t^2 + 1/v + (u-v)*(1/v)^2 := by
  field_simp
  nlinarith [sq_nonneg (u-t*v)]

theorem square_bound (hs : p.Splits) (hd : 0 < p.natDegree) (hx : ∀ i, x < root p i)
    (hh : 0 < h) (hl : h * phi p x < 1) :
    h * (phi p (x+h))^2 < phi p (x+h) + h * second p (x+h) := by
  have hy := advance hx hh hl
  let t := h * phi p (x+h)
  have he (i : indices p) : 2*t*(1/(root p i-(x+h))) ≤
      1/(root p i-x)*t^2 + 1/(root p i-(x+h)) + h*(1/(root p i-(x+h)))^2 := by
    have hu := weighted_square _ _ t (sub_pos.mpr (hx i)) (sub_pos.mpr (hy i))
    rwa [show root p i-x-(root p i-(x+h)) = h by ring] at hu
  have hw := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_add_distrib,sum_add_distrib,←sum_mul,←mul_sum,←mul_sum] at hw
  change 2*t*phi p (x+h) ≤ phi p x*t^2 + phi p (x+h) + h*second p (x+h) at hw
  have hp := phi_pos hs hd hy
  have hc := mul_lt_mul_of_pos_right hl (by positivity : 0 < h * (phi p (x+h))^2)
  unfold t at hw
  linarith only [hw,hc]

#print axioms second_identity
#print axioms square_bound
end KiwiLean.R411.Collar

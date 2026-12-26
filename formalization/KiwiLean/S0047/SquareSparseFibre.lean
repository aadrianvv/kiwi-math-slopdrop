import KiwiLean.S0047.TargetSquareFibers
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Read any subset of target values. First cancel those values on each square image;
then price the entire unread remainder by its unused row energy rather than reading it. -/
namespace KiwiLean.S0047.TargetSquareFibers
open Finset
variable {ι : Type*} [DecidableEq ι]

def sparseCharge (t : Finset ι) (w : ι→ℕ) (sq : ι→ι) (y D : ι→ℤ) :=
  ∑ j ∈ t.image sq, D j * |∑ i ∈ t with sq i=j, (w i:ℤ)*y i|

theorem sparseCharge_bounds {t : Finset ι} {w : ι→ℕ} {sq : ι→ι} {x y D : ι→ℤ}
    (bounds : ∀ j ∈ t.image sq, |x j|≤D j) :
    |pair t w (x ∘ sq) y| ≤ sparseCharge t w sq y D := by
  have fibers : pair t w (x ∘ sq) y = ∑ j ∈ t.image sq, x j * (∑ i ∈ t with sq i=j, (w i:ℤ)*y i) := by
    change (∑ i ∈ t, (w i:ℤ)*x (sq i)*y i) = _
    rw [← Finset.sum_fiberwise_of_maps_to (s:=t) (t:=t.image sq) (fun i h => Finset.mem_image_of_mem sq h)
      (fun i => (w i:ℤ)*x (sq i)*y i)]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
    ring
  rw [fibers]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (bounds j hj) (abs_nonneg _)

/-- `K` is any verified ordinary lower bound and `N` the exact target norm.
The unread part is charged `U*(N−norm(t,y))`, so no target value outside `t`
is needed. The source itself need not be read away from the floor calculation. -/
theorem sparse_fibres_both {s t : Finset ι} {w : ι→ℕ} {sq : ι→ι} {x y D : ι→ℤ}
    {K N U : ℤ} (ht : t ⊆ s) (bounds : ∀ j ∈ t.image sq, |x j|≤D j)
    (ny : norm s w y=N) (tail : norm (s\t) w (x ∘ sq) ≤ U)
    (ordinary : K ≤ pair s w (fun i => (x i)^2) y)
    (hp : sparseCharge t w sq y D < K)
    (gap : U*(N-norm t w y) < (K-sparseCharge t w sq y D)^2) :
    0 < pair s w (fun i => (x i)^2) y + pair s w (x ∘ sq) y ∧
    0 < pair s w (fun i => (x i)^2) y - pair s w (x ∘ sq) y := by
  have e : norm (s\t) w y + norm t w y = norm s w y := Finset.sum_sdiff ht
  have ne : norm (s\t) w y = N - norm t w y := by omega
  have p : 0 ≤ norm (s\t) w y := Finset.sum_nonneg fun i _ => by positivity
  have a := (cs (s:=s\t) (w:=w) (x:=x ∘ sq) (b:=y)).trans (mul_le_mul_of_nonneg_right tail p)
  rw [ne] at a
  have r := a.trans_lt gap
  let H := K-sparseCharge t w sq y D
  have H0 : 0<H := sub_pos.mpr hp
  have lower : -H < pair (s\t) w (x ∘ sq) y := by
    by_contra! h
    have H2 := pow_le_pow_left₀ H0.le (show H ≤ -pair (s\t) w (x ∘ sq) y by omega) 2
    change (pair (s\t) w (x ∘ sq) y)^2 < H^2 at r
    nlinarith
  have upper : pair (s\t) w (x ∘ sq) y < H := by
    by_contra! h
    exact (not_lt_of_ge (pow_le_pow_left₀ H0.le h 2)) r
  have t0 := sparseCharge_bounds (y:=y) (w:=w) bounds
  have tp := le_abs_self (pair t w (x ∘ sq) y)
  have tm := neg_abs_le (pair t w (x ∘ sq) y)
  have add : pair (s\t) w (x ∘ sq) y + pair t w (x ∘ sq) y = pair s w (x ∘ sq) y := Finset.sum_sdiff ht
  dsimp only [H] at lower upper
  omega

#print axioms sparse_fibres_both
end KiwiLean.S0047.TargetSquareFibers

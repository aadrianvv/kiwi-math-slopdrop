import KiwiLean.R411.CentralBounds

/-! # The node product and its deleted factors in (7)

The two derivative identities hold even at the nodes. In particular no
division by the polynomial, and no separate limiting argument, is needed.
-/
noncomputable section
namespace KiwiLean.R411.Central
open Real Finset

variable {m : ℕ} (z : Fin m → ℝ)

def Q (t : ℝ) := ∏ i, (1-t/z i)

def deleted (i : Fin m) (t : ℝ) := ∏ j ∈ univ.erase i, (1-t/z j)

def nodeWeight (K B : ℝ) (i : Fin m) := (2-z i/B)/((2*K+1)*z i)

def width (B t : ℝ) := t*(2-t/B)
def coord (B t : ℝ) := 1-t/B

theorem node_split (i : Fin m) (t : ℝ) :
    Q z t = (1-t/z i) * deleted z i t :=
  (mul_prod_erase _ _ (mem_univ i)).symm

@[simp] theorem Q_zero : Q z 0 = 1 := by simp [Q]
@[simp] theorem deleted_zero (i : Fin m) : deleted z i 0 = 1 := by simp [deleted]

private theorem linear_diff (i : Fin m) (t : ℝ) :
    HasDerivAt (fun x => 1-x/z i) (-(1/z i)) t :=
  ((hasDerivAt_id' t).div_const (z i)).const_sub 1

theorem deleted_diff (i : Fin m) (t : ℝ) : DifferentiableAt ℝ (deleted z i) t :=
  (HasDerivAt.fun_finsetProd (u := univ.erase i) (fun j _ => linear_diff z j t)).differentiableAt

theorem Q_deriv (t : ℝ) :
    HasDerivAt (Q z) (∑ i, -(deleted z i t / z i)) t := by
  have h := HasDerivAt.fun_finsetProd (u := univ) (fun i _ => linear_diff z i t)
  simp only [smul_eq_mul,mul_neg,← mul_div_assoc,mul_one] at h
  exact h

theorem Q_diff (t : ℝ) : DifferentiableAt ℝ (Q z) t := (Q_deriv z t).differentiableAt

theorem Q_second (t : ℝ) :
    HasDerivAt (deriv (Q z)) (∑ i, -(deriv (deleted z i) t / z i)) t := by
  rw [show deriv (Q z) = fun x => ∑ i, -(deleted z i x/z i) from
    funext fun x => (Q_deriv z x).deriv]
  exact HasDerivAt.fun_sum fun i _ =>
    (((deleted_diff z i t).hasDerivAt).div_const (z i)).neg

theorem Q_deriv_diff (t : ℝ) : DifferentiableAt ℝ (deriv (Q z)) t :=
  (Q_second z t).differentiableAt

theorem node_deriv_split (i : Fin m) (t : ℝ) :
    deriv (Q z) t = -(1/z i) * deleted z i t + (1-t/z i)*deriv (deleted z i) t := by
  rw [show Q z = fun y => (1-y/z i)*deleted z i y from funext (node_split z i)]
  exact ((linear_diff z i t).mul (deleted_diff z i t).hasDerivAt).deriv

theorem deleted_squares (t : ℝ) :
    deriv (Q z) t ^2 - Q z t * deriv (deriv (Q z)) t =
      ∑ i, (deleted z i t / z i)^2 := by
  have he := (Q_deriv z t).deriv
  rw [sq (deriv (Q z) t), (Q_second z t).deriv]
  nth_rw 2 [he]
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [node_deriv_split z i t,node_split z i t]
  ring

theorem weighted_squares {B K : ℝ} (hk : 0 ≤ K) (hz : ∀ i, 0 < z i) (t : ℝ) :
    (2*K+1)*(∑ i, nodeWeight z K B i * deleted z i t ^ 2) =
      -2 * coord B t * Q z t * deriv (Q z) t +
      width B t * (deriv (Q z) t ^2 - Q z t * deriv (deriv (Q z)) t) -
      m * (Q z t ^ 2 / B) := by
  rw [deleted_squares, (Q_deriv z t).deriv, mul_sum, mul_sum,mul_sum,← sum_add_distrib,
    show (m:ℝ) * (Q z t ^ 2 / B) = ∑ _ : Fin m, Q z t ^ 2 / B by simp,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [node_split z i t]
  have hi := hz i
  unfold nodeWeight coord width
  field_simp
  ring

theorem weight_sum {B K β : ℝ} (hk : 0 ≤ K) (hz : ∀ i, 0 < z i)
    (hβ : deriv (Q z) 0 = -β) :
    (∑ i, nodeWeight z K B i) = (2*β - m/B)/(2*K+1) := by
  have he := weighted_squares z (B := B) hk hz 0
  simp only [deleted_zero,one_pow,mul_one,coord,zero_div,sub_zero,Q_zero,hβ,
    width,zero_mul,add_zero] at he
  rw [eq_div_iff (by positivity)]
  rw [mul_comm,he]
  ring

#print axioms weighted_squares
#print axioms weight_sum

end KiwiLean.R411.Central

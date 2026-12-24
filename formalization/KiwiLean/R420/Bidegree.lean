module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Algebra.Polynomial.Roots

/-! # A bidegree vanishing argument for the second symmetrization in AFFINE §2

Let f have degrees a < b. If adding a multiple of the first vector
to the second leaves f unchanged, then
f(v - t w, v) = t^b f(v - t w, w).
Comparing the coefficients of t^b proves f(v,w) = 0. This needs
neither an inner product on polynomials nor characteristic zero. -/

public section
noncomputable section
namespace KiwiLean.R420.Bidegree
open Polynomial
set_option autoImplicit false

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {a b : ℕ}

abbrev Form (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (a : ℕ) :=
  MultilinearMap K (fun _ : Fin a => V) K

@[expose] def along (M : Form K V a) (v w : V) : K[X] :=
  ∑ s : Finset (Fin a), C (M (s.piecewise (fun _ => -w) (fun _ => v))) * X ^ s.card

theorem along_eval (M : Form K V a) (v w : V) (t : K) :
    (along M v w).eval t = M (fun _ => v - t • w) := by
  have e : (fun _ : Fin a => v - t • w) =
      (fun _ => t • (-w)) + (fun _ => v) := by
    funext j
    rw [Pi.add_apply,smul_neg,add_comm,sub_eq_add_neg]
  rw [e,M.map_add_univ,along,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro s _
  let m := s.piecewise (fun _ => -w) (fun _ => v)
  have h : s.piecewise (fun _ => t • (-w)) (fun _ => v) =
      s.piecewise (fun i => t • m i) m := by
    funext i
    by_cases hi : i ∈ s <;> simp [m,hi]
  rw [h,M.map_piecewise_smul (fun _ => t) m s,Finset.prod_const,smul_eq_mul,
    eval_mul,eval_C,eval_pow,eval_X,mul_comm]

theorem along_coeff (M : Form K V a) (v w : V) (lt : a < b) :
    (along M v w).coeff b = 0 := by
  rw [along,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro s _
  have small : s.card ≤ a := by simpa using Finset.card_le_univ s
  rw [coeff_C_mul_X_pow,ite_eq_right (lt_of_le_of_lt small lt).ne']

theorem vanish [Infinite K] (lt : a < b) (F : V → Form K V a)
    (G : V → Form K V b)
    (agree : ∀ v w, F w (fun _ => v) = G v (fun _ => w))
    (invariant : ∀ v w, G v (fun _ => v + w) = G v (fun _ => w))
    (v w : V) : G v (fun _ => w) = 0 := by
  have eq : along (F v) v w = X ^ b * along (F w) v w := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_pow,eval_X,along_eval,along_eval,agree,agree]
    have h := invariant (v-t • w) (t • w)
    rw [sub_add_cancel,(G _).map_smul_univ (fun _ => t) (fun _ => w),
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
    exact h
  have z := along_coeff (F v) v w lt
  rw [eq,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,along_eval,
    zero_smul,sub_zero,agree] at z
  exact z

#print axioms vanish
end KiwiLean.R420.Bidegree

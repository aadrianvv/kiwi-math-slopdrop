import KiwiLean.R411.NodalValues
import KiwiLean.R411.NodalRolle

/-! # The polynomial part of the node interpolation -/
noncomputable section
namespace KiwiLean.R411.Central
open Polynomial Finset NearLarge

variable {m : ℕ} (z : Fin m → ℝ)

def productPoly (s : Finset (Fin m)) : ℝ[X] :=
  ∏ i ∈ s, (1 - C ((z i)⁻¹) * X)

def mainPoly (K B a : ℝ) (v : Fin m → ℝ) :=
  C a * productPoly z univ -
    ∑ i, C (nodeWeight z K B i * v i) * (X * productPoly z (univ.erase i))

def tailPoly (r : ℝ) := C (-(1/r)) * (X * productPoly z univ)

def remValue (p : ℝ[X]) (r : ℝ) (Y : ℝ → ℝ) (t : ℝ) :=
  (Y t - p.eval t) / (tailPoly z r).eval t

theorem productPoly_eval (s : Finset (Fin m)) (t : ℝ) :
    (productPoly z s).eval t = ∏ i ∈ s, (1-t/z i) := by
  simp only [productPoly,eval_prod,eval_sub,eval_one,eval_mul,eval_C,eval_X,div_eq_mul_inv]
  exact prod_congr rfl fun _ _ => by rw [mul_comm]

theorem productPoly_degree (s : Finset (Fin m)) : (productPoly z s).natDegree ≤ s.card := by
  unfold productPoly
  refine le_trans (natDegree_prod_le ..) ?_
  refine le_trans (b := ∑ _ ∈ s, 1) (sum_le_sum fun i _ => ?_) (by simp)
  exact natDegree_sub_le .. |>.trans (max_le (by simp)
    ((natDegree_C_mul_le ..).trans natDegree_X_le))

theorem deleted_degree (i : Fin m) : (X * productPoly z (univ.erase i)).natDegree ≤ m := by
  have hi := i.isLt
  have hh := natDegree_mul_le (p := (X:ℝ[X])) (q := productPoly z (univ.erase i))
  refine hh.trans (le_trans (Nat.add_le_add natDegree_X_le (productPoly_degree z _)) ?_)
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  omega

theorem mainPoly_degree (K B a : ℝ) (v : Fin m → ℝ) : (mainPoly z K B a v).natDegree ≤ m := by
  unfold mainPoly
  refine le_trans (natDegree_sub_le ..) (max_le ?_ ?_)
  · exact (natDegree_C_mul_le ..).trans ((productPoly_degree z _).trans_eq (by simp))
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le ..).trans (deleted_degree z i)

theorem tailPoly_degree (r : ℝ) : (tailPoly z r).natDegree ≤ m+1 := by
  refine (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans ?_)
  refine (Nat.add_le_add natDegree_X_le (productPoly_degree z _)).trans ?_
  simp [Nat.add_comm]

theorem mainPoly_eval (K B a : ℝ) (v : Fin m → ℝ) (t : ℝ) :
    (mainPoly z K B a v).eval t =
      a*Q z t - t*(∑ i, nodeWeight z K B i * v i * deleted z i t) := by
  simp only [mainPoly,eval_sub,eval_mul,eval_C,eval_finsetSum,eval_X,productPoly_eval,
    Q,deleted,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem tailPoly_eval (r t : ℝ) : (tailPoly z r).eval t = -(t/r*Q z t) := by
  rw [tailPoly,eval_mul,eval_C,eval_mul,eval_X,productPoly_eval,Q]
  ring

theorem tail_ne {r t : ℝ} (hz : ∀ i, 0 < z i) (hr : 0 < r)
    (ht : 0 < t) (hne : ∀ i, t ≠ z i) : (tailPoly z r).eval t ≠ 0 := by
  rw [tailPoly_eval,neg_ne_zero]
  refine mul_ne_zero (div_ne_zero ht.ne' hr.ne') (prod_ne_zero_iff.mpr fun i _ => ?_)
  exact sub_ne_zero.mpr (Ne.symm (mt (div_eq_one_iff_eq (hz i).ne').mp (hne i)))

theorem rem_identity {p : ℝ[X]} {Y : ℝ → ℝ} {r t : ℝ}
    (hne : (tailPoly z r).eval t ≠ 0) :
    Y t = p.eval t + (tailPoly z r).eval t * remValue z p r Y t := by
  rw [remValue,mul_div_cancel₀ _ hne]
  ring

theorem mainPoly_node {n k : ℕ} {u : Fin (n-k-1) → ℝ} (hk : k < n)
    (hu : ∀ i, 0 < u i) (hq : Q u = normalizedQ n k)
    (a : ℝ) (v : Fin (n-k-1) → ℝ) (i : Fin (n-k-1)) :
    (mainPoly u k (scale n k) a v).eval (u i) = v i * normalizedV n k (u i) := by
  rw [mainPoly_eval,node_Q_zero hu,Finset.sum_eq_single i,V_at_node hk hu hq]
  · ring
  · intro j _ hj
    rw [other_deleted_zero hu (Ne.symm hj),mul_zero]
  · simp

#print axioms mainPoly_degree
#print axioms mainPoly_node
end KiwiLean.R411.Central

import KiwiLean.R411.ChebyshevZeros
import KiwiLean.R411.StationaryComparison

/-! # The Chebyshev nodes supplying the data for both regions

The derivative is normalized at one and evaluated at `1-t/B`. Its
decreasingly ordered roots give strictly increasing nodes in (0,2B).
The mean follows from reflection of the root set.
-/

noncomputable section
namespace KiwiLean.R411.Central
open Polynomial Polynomial.Chebyshev NearLarge
open Spline (D D_eval D_step)

variable {n k : ℕ}

def chebJet (n k j : ℕ) (t : ℝ) :=
  (derivative^[j] (T ℝ n)).eval (coord (scale n k) t)

def normalizedQ (n k : ℕ) (t : ℝ) := chebJet n k (k+1) t / D n (k+1)
def normalizedV (n k : ℕ) (t : ℝ) := chebJet n k k t / D n k

theorem chebJet_deriv (n k j : ℕ) (t : ℝ) :
    HasDerivAt (chebJet n k j) (chebJet n k (j+1) t * -(1/scale n k)) t := by
  unfold chebJet
  rw [Function.iterate_succ_apply']
  exact ((derivative^[j] (T ℝ n)).hasDerivAt (coord (scale n k) t)).comp t
    (((hasDerivAt_id' t).div_const (scale n k)).const_sub 1)

theorem normalizedQ_deriv (n k : ℕ) :
    deriv (normalizedQ n k) = fun t =>
      chebJet n k (k+2) t * -(1/scale n k) / D n (k+1) :=
  funext fun t => ((chebJet_deriv n k (k+1) t).div_const (D n (k+1))).deriv

theorem normalizedQ_second (n k : ℕ) (t : ℝ) :
    deriv (deriv (normalizedQ n k)) t =
      chebJet n k (k+3) t * -(1/scale n k) * -(1/scale n k) / D n (k+1) := by
  rw [normalizedQ_deriv]
  exact (((chebJet_deriv n k (k+2) t).mul_const (-(1/scale n k))).div_const (D n (k+1))).deriv

theorem chebJet_equation (n k j : ℕ) (t : ℝ) :
    (1-coord (scale n k) t ^2)*chebJet n k (j+2) t =
    (2*j+1)*coord (scale n k) t * chebJet n k (j+1) t -
    ((n:ℝ)^2-j^2)*chebJet n k j t := by
  have he := one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) n j (coord (scale n k) t)
  push_cast at he
  exact he

theorem width_coord {B : ℝ} (hb : 0 < B) (t : ℝ) :
    width B t = B*(1-coord B t^2) := by unfold width coord; field_simp; ring

theorem normalizedQ_equation {z : Fin (n-k-1) → ℝ} (hk : k < n)
    (hz : Q z = normalizedQ n k) (t : ℝ) :
    Equation z k (scale n k) (speed n k) t := by
  have hb := scale_pos hk
  have hn : 0 < n := by omega
  have hd : 0 < D n (k+1) := by unfold D; positivity
  have he := chebJet_equation n k (k+1) t
  rw [Nat.cast_add,Nat.cast_one,show 2*((k:ℝ)+1)+1 = 2*k+3 by ring] at he
  have hs : speed n k = ((n:ℝ)^2-((k:ℝ)+1)^2) / scale n k :=
    (eq_div_iff hb.ne').mpr (speed_eq hk)
  rw [Equation,hz,normalizedQ_second,normalizedQ_deriv,normalizedQ,hs,width_coord hb]
  field_simp
  linarith only [he]

theorem normalizedV_deriv (hk : k < n) (t : ℝ) :
    HasDerivAt (normalizedV n k) (-normalizedQ n k t) t := by
  have hb := scale_pos hk
  have hn : 0 < n := by omega
  have hd : 0 < D n k := by unfold D; positivity
  have hd' : D n (k+1) = scale n k * D n k := by
    rw [scale,div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm]
    exact D_step hk
  have he := (chebJet_deriv n k k t).div_const (D n k)
  rw [normalizedQ,hd']
  convert he using 1
  · rfl
  field_simp

theorem chebyshev_nodes (hk : k+1 < n) :
    ∃ (z : Fin (n-k-1) → ℝ) (i : Fin (n-k-1)), RootData n k z i ∧
      StrictMono z ∧ Q z = normalizedQ n k := by
  obtain ⟨x,hx⟩ := ordered_derivatives n (k+1) (n-k-1) (by omega)
  let p := derivative^[k+1] (T ℝ n)
  have hn : 0 < n := by omega
  have hk' : k < n := by omega
  have hd : p.natDegree ≤ n-k-1 := by
    refine le_trans (natDegree_iterate_derivative _ _) ?_
    rw [natDegree_T]
    simp [Nat.sub_sub]
  have hb := scale_pos hk'
  have he : p.eval 1 = D n (k+1) := D_eval hn hk.le
  have hp : p.eval 1 ≠ 0 := by rw [he]; unfold D; positivity
  have hs := hx.sum_zero hd hp (derivative_root_symmetry n (k+1))
  let z := fun j => scale n k * (1-x j)
  let i : Fin (n-k-1) := ⟨0,by omega⟩
  have hm : StrictMono z := by
    intro a b hab
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left (hx.1 hab) _) hb
  have hq : Q z = normalizedQ n k := by
    funext t
    have hh := hx.recenter hd hb t
    change p.eval (1-t/scale n k) = p.eval 1 * Q z t at hh
    change Q z t = p.eval (1-t/scale n k) / D n (k+1)
    rw [← he,hh,mul_div_cancel_left₀ _ hp]
  refine ⟨z,i,⟨?_,?_,?_,?_,normalizedQ_equation hk' hq⟩,hm,hq⟩
  · intro j
    exact mul_pos hb (sub_pos.mpr (hx.2.1 j).2)
  · intro j
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [(hx.2.1 j).1] : 1-x j ≤ 2) hb.le
  · intro j hj
    exact hm (lt_of_le_of_ne (show i ≤ j from Nat.zero_le _) (Ne.symm hj))
  · unfold z
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,hs]
    simp [mul_comm]

#print axioms normalizedV_deriv
#print axioms chebyshev_nodes
end KiwiLean.R411.Central

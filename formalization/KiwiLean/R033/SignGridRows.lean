import Mathlib.Data.Nat.Dist
import KiwiLean.R033.JumpWeight

/-! Taking adjacent differences converts the sign matrix product into local entries. The second difference is the killed walk row. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

open Matrix

def signGridMatrix (N : ℕ) (h : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - sechGridS N * sechGridA N h

theorem gridS_adjacent {N : ℕ} {i j : Fin N} (adj : i.val+1 = j.val) (k : Fin N) :
    sechGridS N i k - sechGridS N j k = (if k=i then 1 else 0) + (if k=j then 1 else 0) := by
  simp only [sechGridS,of_apply]
  split_ifs <;> first | norm_num1; done | omega

theorem gridMatrix_adjacent {N : ℕ} {i j : Fin N} (adj : i.val+1 = j.val) (h : ℝ)
    (k : Fin N) :
    signGridMatrix N h i k - signGridMatrix N h j k =
      (1 : Matrix (Fin N) (Fin N) ℝ) i k - (1 : Matrix (Fin N) (Fin N) ℝ) j k -
      (sechGridA N h i k + sechGridA N h j k) := by
  have H : (sechGridS N * sechGridA N h) i k - (sechGridS N * sechGridA N h) j k =
      sechGridA N h i k + sechGridA N h j k := by
    rw [Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_sub_distrib]
    simp_rw [←sub_mul,gridS_adjacent adj,add_mul,Finset.sum_add_distrib]
    simp
  simp only [signGridMatrix,Matrix.sub_apply]
  linarith

theorem gridA_apply {N : ℕ} (h : ℝ) (i j : Fin N) :
    sechGridA N h i j = sechGridS N i j * sechAlpha h (Nat.dist i.val j.val) := rfl

theorem gridMatrix_interior {N : ℕ} {i j k : Fin N}
    (a : i.val+1 = j.val) (b : j.val+1 = k.val) (h : ℝ) (u : Fin N) :
    (2 * signGridMatrix N h j u - signGridMatrix N h i u - signGridMatrix N h k u)/4 =
      (if j=u then 1 else 0) - jumpWeight h (Nat.dist j.val u.val) := by
  have H := gridMatrix_adjacent a h u
  have L := gridMatrix_adjacent b h u
  have eq : 2 * signGridMatrix N h j u - signGridMatrix N h i u - signGridMatrix N h k u =
      2 * (if j=u then (1:ℝ) else 0) +
      (sechGridA N h i u - (if i=u then 1 else 0)) -
      (sechGridA N h k u + (if k=u then 1 else 0)) := by
    simp only [Matrix.one_apply] at H L
    linarith
  have val : sechAlpha h 0 = 1 := by
    simp only [sechAlpha,Nat.cast_zero,zero_mul,zero_div,cosh_zero,inv_one,arcsin_one]
    field_simp
  rw [eq,jumpWeight]
  rcases lt_trichotomy j u with p|rfl|p
  · have e : sechGridA N h k u + (if k=u then 1 else 0) =
        sechAlpha h (Nat.dist j.val u.val - 1) := by
      rcases lt_or_eq_of_le (show k ≤ u by omega) with z|rfl
      · simp only [gridA_apply,of_apply,sechGridS,ite_eq_left z,one_mul,ite_eq_right z.ne,add_zero]
        congr 1
        unfold Nat.dist
        omega
      simp [gridA_apply,sechGridS,show Nat.dist j.val k.val - 1 = 0 by unfold Nat.dist; omega,val]
    have q : i < u := by omega
    rw [e,ite_eq_right p.ne,ite_eq_right q.ne,
      ite_eq_right (show Nat.dist j.val u.val ≠ 0 by unfold Nat.dist; omega)]
    simp only [gridA_apply,sechGridS,of_apply,ite_eq_left q,
      show Nat.dist i.val u.val = Nat.dist j.val u.val + 1 by unfold Nat.dist; omega]
    ring
  · have q : i < j := by omega
    have r : j < k := by omega
    rw [show Nat.dist j.val j.val = 0 by simp [Nat.dist]]
    simp [gridA_apply,sechGridS,q,r,q.ne,r.ne',r.not_gt,
      show Nat.dist i.val j.val = 1 by unfold Nat.dist; omega,
      show Nat.dist k.val j.val = 1 by unfold Nat.dist; omega]
    ring
  · have e : sechGridA N h i u - (if i=u then 1 else 0) =
        -sechAlpha h (Nat.dist j.val u.val - 1) := by
      rcases lt_or_eq_of_le (show u ≤ i by omega) with z|rfl
      · simp only [gridA_apply,of_apply,sechGridS,ite_eq_right z.not_gt,ite_eq_left z,
          neg_one_mul,ite_eq_right z.ne',sub_zero]
        congr 2
        unfold Nat.dist
        omega
      simp [gridA_apply,sechGridS,show Nat.dist j.val u.val - 1 = 0 by unfold Nat.dist; omega,val]
    have q : u < k := by omega
    rw [e,ite_eq_right p.ne',ite_eq_right q.ne',
      ite_eq_right (show Nat.dist j.val u.val ≠ 0 by unfold Nat.dist; omega)]
    simp only [gridA_apply,sechGridS,of_apply,ite_eq_right q.not_gt,ite_eq_left q,
      show Nat.dist k.val u.val = Nat.dist j.val u.val + 1 by unfold Nat.dist; omega]
    ring

#print axioms gridMatrix_interior
end KiwiLean.R033

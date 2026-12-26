import KiwiLean.S0003.ShellRotation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Classical Newton kernels regularized at the origin. Summing
the coordinate second derivatives gives a nonpositive Laplacian. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement

variable {d : ℕ} (i : Fin d)

def axis := EuclideanSpace.single i (1:ℝ)

lemma axis_unit : ‖axis i‖ = 1 := by simp [axis]

lemma axis_diag (v : Space d) (t : ℝ) :
    (v + t • axis i) i = v i + t := by simp [axis]

lemma axis_sq (v : Space d) (t : ℝ) :
    ‖v + t • axis i‖^2 = ‖v‖^2 + 2 * t * v i + t^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,axis_unit,mul_one,
    Real.norm_eq_abs,sq_abs]
  simp only [axis,EuclideanSpace.inner_single_right,one_mul,conj_trivial]
  ring

def k₁ (a : ℝ) (v : Space d) :=
  2 * v i * power d * (‖v‖^2 + a) ^ (power d - 1)

def k₂ (a : ℝ) (v : Space d) :=
  2 * power d * (‖v‖^2 + a) ^ (power d - 1) +
  4 * (v i)^2 * power d * (power d - 1) * (‖v‖^2 + a) ^ (power d - 2)

variable {a : ℝ} (ap : 0 < a)
include ap

lemma base_deriv (v : Space d) (t p : ℝ) :
    HasDerivAt (fun s => (‖v + s • axis i‖^2 + a)^p)
      (2 * (v + t • axis i) i * p * (‖v + t • axis i‖^2 + a)^(p-1)) t := by
  apply HasDerivAt.rpow_const _ (Or.inl (by positivity))
  simp_rw [axis_sq,axis_diag]
  have H := hasDerivAt_id' t
  exact (((((H.const_mul 2).mul_const (v i)).const_add (‖v‖^2)).add
    (H.pow 2)).add_const a).congr_deriv (by ring)

lemma second_deriv (v : Space d) (t : ℝ) :
    HasDerivAt (fun s => k₁ i a (v + s • axis i)) (k₂ i a (v + t • axis i)) t := by
  have H : HasDerivAt (fun s => 2 * (v + s • axis i) i * power d) (2 * power d) t := by
    simp_rw [axis_diag]
    exact (((hasDerivAt_id' t).const_add (v i)).const_mul 2).mul_const (power d) |>.congr_deriv
      (by ring)
  apply (H.mul (base_deriv i ap v t (power d - 1))).congr_deriv
  unfold k₂
  rw [show power d-1-1=power d-2 by ring]
  ring

lemma k₁_cont : Continuous (k₁ i a) := by
  have H : Continuous (fun v : Space d => v i) := PiLp.continuous_apply _ _ _
  exact ((continuous_const.mul H).mul continuous_const).mul
    (((continuous_id.norm.pow 2).add continuous_const).rpow_const (fun _ => Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) ap).ne'))

lemma k₂_cont : Continuous (k₂ i a) := by
  have H : Continuous (fun v : Space d => v i) := PiLp.continuous_apply _ _ _
  have P (p : ℝ) : Continuous (fun v : Space d => (‖v‖^2+a)^p) :=
    ((continuous_id.norm.pow 2).add continuous_const).rpow_const (fun _ => Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) ap).ne')
  exact (continuous_const.mul (P _)).add
    ((((continuous_const.mul (H.pow 2)).mul continuous_const).mul continuous_const).mul (P _))

lemma laplace_nonpos (hd : 3 ≤ d) (v : Space d) :
    ∑ i, k₂ i a v ≤ 0 := by
  have p : power d ≤ 0 := by
    unfold power
    have H : (3:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have q : 0 < ‖v‖^2 + a := by positivity
  have E : (‖v‖^2 + a) ^ (power d - 1) =
      (‖v‖^2 + a) ^ (power d - 2) * (‖v‖^2+a) := by
    rw [show power d - 1 = power d - 2 + 1 by ring,rpow_add_one q.ne']
  simp only [k₂,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq,E]
  apply le_trans (le_of_eq (b := 2 * d * power d * a *
    (‖v‖^2 + a) ^ (power d - 2)) ?_) ?_
  · unfold power
    ring
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) p) ap.le) (by positivity)

end Newton
end KiwiLean.S0003

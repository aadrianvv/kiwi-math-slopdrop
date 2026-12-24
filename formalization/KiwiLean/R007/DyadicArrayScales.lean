import KiwiLean.R007.DyadicBoundaryMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! An actual dyadic choice of the integer size, number of independent
chunks and normal quantile mesh. A maximal union over each group or
each physical letter can be absorbed at any sufficiently high moment,
losing only half a mesh power. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Finset Real

def fullLength (j:ℕ):ℕ:=2^j
def chunkLength (j:ℕ):ℕ:=2^(j/2)
def chunkCount (j:ℕ):ℕ:=2^(j-j/2)
def costMesh (j:ℕ):ℕ:=2^(j/96)

theorem true_dyadic_shapes (j:ℕ):
    chunkCount j*chunkLength j=fullLength j ∧ 0<costMesh j ∧ (costMesh j)^48≤chunkLength j ∧
    chunkLength j≤2^47*(costMesh j)^48 ∧ chunkCount j≤2^48*(costMesh j)^48 ∧
    (costMesh j)^96≤fullLength j ∧ fullLength j≤2^95*(costMesh j)^96:=by
  constructor
  · unfold chunkCount chunkLength fullLength;rw [←pow_add,Nat.sub_add_cancel (Nat.div_le_self _ _)]
  constructor
  · unfold costMesh;positivity
  constructor
  · unfold costMesh chunkLength;rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · unfold costMesh chunkLength;rw [←pow_mul,←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · unfold costMesh chunkCount;rw [←pow_mul,←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · unfold costMesh fullLength;rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
  · unfold costMesh fullLength;rw [←pow_mul,←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)

theorem dyadic_absorb_boundary (K:ℝ)(hk:1≤K)(p:ℕ)(large:96≤p):
    K^48*(K^47)^p≤(K^47*√K)^p:=by
  have K0:0≤K:=zero_le_one.trans hk
  have S:1≤√K:=(Real.le_sqrt (by norm_num) K0).mpr (by simpa only [one_pow] using hk)
  have E:K^48=(√K)^96:=by
    rw [show 96=2*48 by decide,pow_mul,Real.sq_sqrt K0]
  have H:=pow_le_pow_right₀ S large
  rw [E,mul_pow]
  exact (mul_le_mul_of_nonneg_right H (pow_nonneg (pow_nonneg K0 _) _)).trans_eq (mul_comm _ _)

theorem dyadic_power_saving (j:ℕ):
    let K:ℝ:=costMesh j
    K^47*√K ≤ (fullLength j:ℝ)^((1/2:ℝ)-1/192) :=by
  intro K
  have Kp:0<K:=by dsimp only [K];exact_mod_cast (true_dyadic_shapes j).2.1
  have H:K^96≤(fullLength j:ℝ):=by dsimp only [K];exact_mod_cast (true_dyadic_shapes j).2.2.2.2.2.1
  have R:=Real.rpow_le_rpow (pow_nonneg Kp.le 96) H (by norm_num : (0:ℝ)≤1/2-1/192)
  refine le_trans (le_of_eq ?_) R
  rw [←Real.rpow_natCast K 96,←Real.rpow_mul Kp.le,Real.sqrt_eq_rpow,←Real.rpow_natCast K 47,←Real.rpow_add Kp]
  congr 1 <;> norm_num

#print axioms true_dyadic_shapes
#print axioms dyadic_power_saving
end KiwiLean.R007.BlockApprox

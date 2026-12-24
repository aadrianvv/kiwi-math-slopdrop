import KiwiLean.R007.PrefixChernoff
import KiwiLean.R007.MaximalRoundCoupling
/-! Genuine sub-Gaussian concentration for the maximum of *all*
partition rounding errors. No factor K occurs in front of the tail. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal

def slopeProxy (M:ℝ) (d j:ℕ):NNReal:=
  ∑i:Fin d,(‖cutSlope j i.val*meshStep M i.val-(-(cutSlope j i.val*meshStep M i.val))‖₊/2)^2

theorem slopeProxy_upper (M:ℝ) (hM:0<M) (d j:ℕ):
    (slopeProxy M d j:ℝ)≤(d:ℝ)/M^2 := by
  unfold slopeProxy;push_cast
  calc
    _ ≤ ∑_i:Fin d,(1/M)^2 := by
      apply sum_le_sum;intro i _
      let v:=cutSlope j i.val*meshStep M i.val
      have vp:0≤v:=mul_nonneg (cutSlope_nonneg ..) (by unfold meshStep;positivity)
      change (‖v-(-v)‖/2)^2≤_
      rw [Real.norm_eq_abs,sub_neg_eq_add,abs_of_nonneg (add_nonneg vp vp),show (v+v)/2=v by ring]
      exact pow_le_pow_left₀ vp (slope_mesh M hM j i.val) 2
    _ = _ := by simp;ring

theorem actual_capped_subgaussian_max (M:ℝ) (hM:0<M) {d K:ℕ} (hd:0<d) (hK:0<K) {u:ℝ} (hu:0≤u):
    ((expNoise d).prod (expNoise d)).real {z|∃k≤K,u≤|signedCutError M k z|} ≤
      2*Real.exp (-(M^2*u^2)/(2*(d:ℝ)*(K:ℝ)^2)) := by
  let t:=M^2*u/((d:ℝ)*K)
  have pd:0<(d:ℝ):=by exact_mod_cast hd
  have pK:0<(K:ℝ):=by exact_mod_cast hK
  have t0:0≤t:=by dsimp [t];positivity
  have H(j:ℕ): HasSubgaussianMGF (@wingIncrement d M j) (slopeProxy M d j) ((expNoise d).prod (expNoise d)) :=
    signed_row_subGaussian (fun i:Fin d=>meshStep M i.val) (fun i=>cutSlope j i.val)
      (fun i=>by unfold meshStep;positivity) (fun i=>cutSlope_nonneg j i.val)
  have A:=prefixes_chernoff ((expNoise d).prod (expNoise d)) hK (fun j=>@wingIncrement d M j)
    (slopeProxy M d) ((d:ℝ)/M^2) (fun j _=>H j) (fun j _=>slopeProxy_upper M hM d j) u t t0
  simp_rw [cut_error_telescope]
  refine A.trans_eq ?_;congr 2;dsimp [t];field_simp;ring

#print axioms actual_capped_subgaussian_max
end KiwiLean.R007.BlockFourier

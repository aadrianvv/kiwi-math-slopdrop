import KiwiLean.R007.ActualCutCoupling
import Mathlib.Algebra.Order.Chebyshev
/-! All integer cuts on the same pair of true exponential/geometric
wings. A single square-energy estimate controls every cut k ≤ K;
no union bound in k, logarithmic loss, or Gaussian surrogate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Filter

def cutSlope (j i:ℕ) : ℝ := if j < i + 1 then ((i:ℝ)+1)⁻¹ else 0

theorem cap_sum_slopes (k i:ℕ) : meshWeight k i = ∑j∈range k,cutSlope j i := by
  have P:0<(i:ℝ)+1:=by positivity
  have E:meshWeight k i=((min k (i+1):ℕ):ℝ)/((i:ℝ)+1) := by
    unfold meshWeight;push_cast;rw [←min_div_div_right P.le,div_self P.ne'];exact min_comm _ _
  rw [E]
  unfold cutSlope
  rw [←sum_filter]
  have F:(range k).filter (fun j=>j < i + 1)=range (min k (i+1)):=by
    ext j;simp [lt_min_iff]
  rw [F];simp [div_eq_mul_inv]

def wingIncrement {d:ℕ} (M:ℝ) (j:ℕ) (z:(Fin d→ℝ)×(Fin d→ℝ)) : ℝ :=
  rowLoss (fun i=>meshStep M i.val) (fun i=>cutSlope j i.val) z.1 -
    rowLoss (fun i=>meshStep M i.val) (fun i=>cutSlope j i.val) z.2

theorem cut_error_telescope {d:ℕ} (M:ℝ) (k:ℕ) (z:(Fin d→ℝ)×(Fin d→ℝ)) :
    signedCutError M k z=∑j∈range k,wingIncrement M j z := by
  have E(x:Fin d→ℝ):rowLoss (fun i=>meshStep M i.val) (fun i=>meshWeight k i.val) x =
      ∑j∈range k,rowLoss (fun i=>meshStep M i.val) (fun i=>cutSlope j i.val) x := by
    unfold rowLoss;simp_rw [cap_sum_slopes,Finset.sum_mul];rw [sum_comm]
  rw [signedCutError_eq,E,E,←sum_sub_distrib];rfl

theorem cutSlope_nonneg (j i:ℕ):0≤cutSlope j i := by unfold cutSlope;split <;> positivity

theorem slope_mesh (M:ℝ) (hM:0<M) (j i:ℕ):
    cutSlope j i * meshStep M i ≤ 1/M := by
  unfold cutSlope meshStep
  split
  · have h:((i:ℝ)+1)≠0:=by positivity
    field_simp;norm_num
  · simp [hM.le]

theorem wingIncrementLp {d:ℕ} (M:ℝ) (hM:0<M) (j:ℕ):
    MemLp (@wingIncrement d M j) 2 ((expNoise d).prod (expNoise d)) := by
  have L:=rowLossLp (fun i:Fin d=>meshStep M i.val) (fun i=>cutSlope j i.val)
    (fun i=>by unfold meshStep;positivity) (fun i=>cutSlope_nonneg _ _)
  exact (L.comp_fst _).sub (L.comp_snd _)

theorem wingIncrement_energy (M:ℝ) (hM:0<M) (d j:ℕ):
    (∫z:(Fin d→ℝ)×(Fin d→ℝ),(wingIncrement M j z)^2 ∂(expNoise d).prod (expNoise d))
      ≤ (d:ℝ)/(2*M^2) := by
  apply (signed_rounding_mse (fun i:Fin d=>meshStep M i.val) (fun i=>cutSlope j i.val)
    (fun i=>by unfold meshStep;positivity) (fun i=>cutSlope_nonneg _ _)).trans
  calc
    _ ≤ 2*∑_i:Fin d,(1/M/2)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum;intro i _
      exact pow_le_pow_left₀ (by dsimp [meshStep];positivity [cutSlope_nonneg j i.val])
        (div_le_div_of_nonneg_right (slope_mesh M hM j i.val) (by norm_num)) _
    _ = _ := by simp;ring

/-- A deterministic energy domination valid for *all* original cuts,
including k=0, on a single outcome. -/
theorem cut_error_dom {d:ℕ} (M:ℝ) {k K:ℕ} (hk:k≤K) (z:(Fin d→ℝ)×(Fin d→ℝ)) :
    (signedCutError M k z)^2≤(K:ℝ)*∑j∈range K,(wingIncrement M j z)^2 := by
  rw [cut_error_telescope]
  apply (sq_sum_le_card_mul_sum_sq (s:=range k) (f:=fun j=>wingIncrement M j z)).trans
  simp only [card_range]
  exact mul_le_mul (by exact_mod_cast hk)
    (sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _=>sq_nonneg _))
    (sum_nonneg fun _ _=>sq_nonneg _) (by positivity)

/-- True pathwise rounding coupling. If d is of order M, every cut up
to K costs only O(sqrt(K/M)) after normalization by sqrt K. -/
theorem all_capped_tests_tail (M:ℝ) (hM:0<M) (d K:ℕ) (ε:ℝ) (hε:0<ε) :
    ε^2*((expNoise d).prod (expNoise d)).real
      {z | ∃k≤K,ε≤|signedCutError M k z|} ≤ (K:ℝ)^2 * d/(2*M^2) := by
  let μ:Measure ((Fin d→ℝ)×(Fin d→ℝ)):=(expNoise d).prod (expNoise d)
  let F(z:(Fin d→ℝ)×(Fin d→ℝ)):ℝ:=(K:ℝ)*∑j∈range K,(wingIncrement M j z)^2
  have L(j:ℕ): Integrable (fun z=>(wingIncrement M j z)^2) μ := (wingIncrementLp M hM j).integrable_sq
  have I:Integrable F μ := (integrable_finsetSum (range K) (fun j _=>L j)).const_mul _
  have N(z):0≤F z:=by dsimp [F];positivity
  have H:=mul_meas_ge_le_integral_of_nonneg (μ:=μ) (ae_of_all _ N) I (ε^2)
  have S : {z | ∃k≤K, ε≤|signedCutError M k z|}⊆ {z | ε^2≤F z} := by
    rintro z ⟨k,hk,C⟩
    calc ε^2 ≤ |signedCutError M k z|^2 := pow_le_pow_left₀ hε.le C 2
         _ = _ := sq_abs _
         _ ≤ _ := cut_error_dom M hk z
  apply ((mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) S) (sq_nonneg _)).trans H).trans
  change (∫z,(K:ℝ)*∑j∈range K,(wingIncrement M j z)^2 ∂μ)≤_
  rw [integral_const_mul,integral_finsetSum _ (fun j _=>L j)]
  calc
    _ ≤ (K:ℝ)*∑_j∈range K,(d:ℝ)/(2*M^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun j _=>wingIncrement_energy M hM d j
    _ = _ := by simp;ring

#print axioms all_capped_tests_tail
end KiwiLean.R007.BlockFourier

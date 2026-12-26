import KiwiLean.R007.ChunkRosenthal
import KiwiLean.R033.CltArray
/-! All-even-order moment estimates on the actual independent
heterogeneous row laws. In particular these apply to centered errors
from independent couplings with geometrically varying marginals. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Moments
open MeasureTheory ProbabilityTheory Finset Real KiwiLean.R033
open scoped ENNReal MeasureTheory
theorem abs_add_upper (x y:ℝ) (p:ℕ):
    |x+y|^p≤2^p*(|x|^p+|y|^p):=by
  rcases le_total |x| |y| with h|h
  · have H:|x+y|≤2*|y|:=(abs_add_le ..).trans (by linarith)
    have K:=pow_le_pow_left₀ (abs_nonneg _) H p
    rw [mul_pow] at K
    have B:2^p*|y|^p≤2^p*(|x|^p+|y|^p):=mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg (abs_nonneg x) p)) (show (0:ℝ)≤2^p by positivity)
    exact K.trans B
  · have H:|x+y|≤2*|x|:=(abs_add_le ..).trans (by linarith)
    have K:=pow_le_pow_left₀ (abs_nonneg _) H p
    rw [mul_pow] at K
    exact K.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (abs_nonneg y) p)) (by positivity))

theorem conv_abs_int (μ ν:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p:ℕ) (I:Integrable (fun x:ℝ=>|x|^p) μ) (H:Integrable (fun x:ℝ=>|x|^p) ν):
    Integrable (fun x:ℝ=>|x|^p) (μ ∗ ν):=by
  let f:ℝ→ℝ:=fun x=>|x|^p
  have sm:Measurable f:=by fun_prop
  rw [Measure.conv,integrable_map_measure sm.aestronglyMeasurable (by fun_prop)]
  have fi:Integrable (fun z:ℝ×ℝ=>f z.1) (μ.prod ν):=
    measurePreserving_fst.integrable_comp_of_integrable I
  have si:Integrable (fun z:ℝ×ℝ=>f z.2) (μ.prod ν):=
    measurePreserving_snd.integrable_comp_of_integrable H
  exact Integrable.mono' ((fi.add si).const_mul ((2:ℝ)^p)) (by fun_prop) (ae_of_all _ fun z=>by
    change ‖|z.1+z.2|^p‖≤2^p*(|z.1|^p+|z.2|^p)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)]
    exact abs_add_upper _ _ _)

theorem row_abs_int (ν:ℕ→Measure ℝ) [∀i,IsProbabilityMeasure (ν i)]
    (p:ℕ) (H:∀i,Integrable (fun x:ℝ=>|x|^p) (ν i)) (n:ℕ):
    Integrable (fun x:ℝ=>|x|^p) (arraySumLaw ν n):=by
  induction n with
  | zero=>change Integrable (fun x:ℝ=>|x|^p) (Measure.dirac (0:ℝ));exact integrable_dirac (by finiteness)
  | succ n ih=>exact conv_abs_int _ _ p (H _) ih

theorem row_moment_bound (ν:ℕ→Measure ℝ) [∀i,IsProbabilityMeasure (ν i)]
    (p:ℕ) (hp:2≤p) (even:Even p) (H:∀i,Integrable (fun x:ℝ=>|x|^p) (ν i))
    (Z:∀ i,(∫x,x ∂ν i)=0) (n:ℕ):
    1+moment (arraySumLaw ν n) p ≤
       rexp (2^p*∑i∈range n,(moment (ν i) 2+moment (ν i) p)) :=by
  apply moment_telescope _ _ _ (by positivity)
    (fun i=>add_nonneg (integral_nonneg (fun _=>by positivity)) (integral_nonneg (fun _=>by positivity))) _ _ n
  · simp [moment,arraySumLaw,show p≠0 by omega]
  · intro j
    have K:=moment_one_step (arraySumLaw ν j) (ν j) p hp even (row_abs_int _ p H j) (H j) (Z j)
    change 1+moment (ν j ∗ arraySumLaw ν j) p≤_
    rw [Measure.conv_comm]
    unfold moment at ⊢
    rw [Measure.conv,integral_map (by fun_prop) (by fun_prop)]
    exact K

/-- Elementary all-prefix price for arbitrarily high moments:
no martingale theorem is needed because the final application can
increase its moment order arbitrarily to absorb the prefix count. -/
theorem prefix_charge {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {n:ℕ} (S:Fin (n+1)→Ω→ℝ) (ma:∀j,Measurable (S j)) {p:ℕ}
    (H:∀j,Integrable (fun w=>|S j w|^p) μ) {K:ℝ} (B:∀j,∫w,|S j w|^p ∂μ≤K):
    ∃F:Ω→ℝ, Measurable F ∧ Integrable F μ ∧ (∀w j,|S j w|^p≤F w) ∧ (∫w,F w ∂μ)≤(n+1)*K:=by
  let F:=fun w=>∑j:Fin (n+1),|S j w|^p
  refine ⟨F,Finset.measurable_fun_sum _ (fun j _=>by fun_prop),
    integrable_finsetSum _ (fun j _=>H j),fun w j=>single_le_sum (f:=fun i=>|S i w|^p) (fun _ _=>by positivity) (mem_univ j),?_⟩
  unfold F
  rw [integral_finsetSum _ (fun j _=>H j)]
  calc _≤∑_j:Fin (n+1),K:=sum_le_sum fun j _=>B j
       _=_:=by simp
#print axioms row_moment_bound
#print axioms prefix_charge
end KiwiLean.R007.Moments

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Tactic

/-! # A meromorphic end at infinity gives an actual polynomial

Removing the leading coefficient uses the genuine analytic divided difference at
zero. This avoids an appeal to rationality of meromorphic functions on a compact
Riemann surface. -/
namespace KiwiLean.R405
open Set Filter Topology Polynomial
open scoped Polynomial

/-- An entire function with a regularized reciprocal germ of order n is the
evaluation of a concrete polynomial of degree at most n (including n=0). -/
theorem polynomial_of_polar_end (n : ℕ) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ w in 𝓝[≠] (0:ℂ), g w = w^n * f w⁻¹) :
    ∃ P : ℂ[X], P.natDegree ≤ n ∧ ∀ z, f z=P.eval z := by
  induction n generalizing f g with
  | zero =>
    have ht : Tendsto (Inv.inv : ℂ → ℂ) (cocompact ℂ) (𝓝[≠] 0) := by
      rw [← Metric.cobounded_eq_cocompact]; exact Filter.tendsto_inv₀_cobounded'
    have hcomp := hg.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
    have hlim : Tendsto f (cocompact ℂ) (𝓝 (g 0)) := by
      apply hcomp.congr'
      filter_upwards [ht.eventually he] with z hz
      simpa only [Function.comp_apply,inv_inv,pow_zero,one_mul] using hz
    refine ⟨C (g 0),by simp,fun z => ?_⟩
    simpa only [eval_C] using hf.apply_eq_of_tendsto_cocompact z hlim
  | succ n ih =>
    let F (z : ℂ) := f z - g 0*z^(n+1)
    have hF : Differentiable ℂ F := hf.sub ((differentiable_id.pow _).const_mul _)
    have hG : AnalyticAt ℂ (dslope g 0) 0 :=
      let ⟨_,hp⟩ := hg
      hp.has_fpower_series_dslope_fslope.analyticAt
    have H : ∀ᶠ w in 𝓝[≠] (0:ℂ), dslope g 0 w=w^n*F w⁻¹ := by
      filter_upwards [he,self_mem_nhdsWithin] with w hw hn
      have hw0 : w≠0 := hn
      rw [dslope_of_ne _ hw0,slope_def_field,sub_zero,hw]
      dsimp only [F]
      rw [inv_pow]; field_simp [hw0]; ring
    obtain ⟨P,hP,hval⟩ := ih hF hG H
    refine ⟨P+C (g 0)*X^(n+1), natDegree_add_le_of_degree_le (Nat.le_succ_of_le hP)
      ((natDegree_C_mul_le ..).trans (natDegree_X_pow_le _)),?_⟩
    intro z
    have H' := hval z
    dsimp only [F] at H'
    simpa only [eval_add,eval_mul,eval_C,eval_pow,eval_X] using (sub_eq_iff_eq_add.mp H')

/-- When f is analytic only away from zero, its two actual meromorphic germs still
yield a single finite Laurent polynomial; no assumptions at the placeholder f(0). -/
theorem laurent_of_meromorphic_ends {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, z≠0 → AnalyticAt ℂ f z)
    (h0 : MeromorphicAt f 0) (hinf : MeromorphicAt (fun z : ℂ => f z⁻¹) 0) :
    ∃ m : ℕ, ∃ P : ℂ[X], ∀ z : ℂ, z≠0 → f z=P.eval z/z^m := by
  obtain ⟨m,hm⟩ := h0
  obtain ⟨n,hn⟩ := hinf
  let F (z : ℂ) := z^m*f z
  let g (w : ℂ) := w^n*f w⁻¹
  have hF : Differentiable ℂ F := by
    intro z
    rcases eq_or_ne z 0 with rfl|hz
    · simpa only [F,sub_zero,smul_eq_mul] using hm.differentiableAt
    · exact ((differentiableAt_id.pow m).mul (hf z hz).differentiableAt)
  have hg : AnalyticAt ℂ g 0 := by simpa only [g,sub_zero,smul_eq_mul] using hn
  have He : ∀ᶠ w in 𝓝[≠] (0:ℂ), g w=w^(n+m)*F w⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : w≠0 := hw
    simp [F,g,pow_add,inv_pow,hw0, ← mul_assoc]
  obtain ⟨P,_,hP⟩ := polynomial_of_polar_end (n+m) hF hg He
  refine ⟨m,P,fun z hz => (eq_div_iff (pow_ne_zero _ hz)).mpr ?_⟩
  simpa only [F,mul_comm (z^m)] using hP z

#print axioms polynomial_of_polar_end
#print axioms laurent_of_meromorphic_ends
end KiwiLean.R405

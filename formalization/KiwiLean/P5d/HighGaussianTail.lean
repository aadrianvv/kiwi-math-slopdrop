import KiwiLean.P5d.HighIdentity
import KiwiLean.P5d.HighWindow
import KiwiLean.P5d.GaussianExcursion

/-! Marginal estimates for the reference Gaussian stream. A fixed
Laplace parameter is enough; reflection estimates are unnecessary. -/
namespace KiwiLean.P5d.High
open MeasureTheory ProbabilityTheory Finset Real
noncomputable section

variable {d n M L : ℕ} {r : ℝ}

theorem standard_coord (i : Fin d) : HasLaw (fun x : VectorD d ↦ x i)
    (gaussianReal 0 1) (standard d) := by
  refine ⟨(measurable_pi_apply i).aemeasurable,?_⟩
  change (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)).map (Function.eval i) = _
  rw [Measure.pi_map_eval]
  simp

theorem standard_excursion (hr : 0 ≤ r) (d : ℕ) :
    (standard d).real {x | r < ‖x‖} ≤ d*(2*exp (1/2-r)) := by
  let F (i : Fin d) := {x : VectorD d | r ≤ |x i|}
  have hs : {x : VectorD d | r < ‖x‖} ⊆ ⋃ i, F i := by
    intro x hx
    by_contra he
    apply (show r < ‖x‖ from hx).not_ge
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact (lt_of_not_ge (fun hh ↦ he (Set.mem_iUnion.mpr ⟨i,hh⟩))).le
  refine (measureReal_mono hs (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le _).trans ?_)
  have hh (i : Fin d) : (standard d).real (F i) ≤ 2*exp (1/2-r) := by
    simpa only [NNReal.coe_one] using gaussian_abs_tail (standard_coord i) r
  have ht := sum_le_sum (s := (univ : Finset (Fin d))) (fun i _ ↦ hh i)
  rwa [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht

theorem endpoint_tail (hr : 0 ≤ r) (d n : ℕ) :
    (law d).real {ω | r*√n < ‖walk (streamSteps ω) n‖} ≤ d*(2*exp (1/2-r)) := by
  let S := {x : VectorD d | r*√n < ‖x‖}
  have hm : MeasurableSet S := measurableSet_lt measurable_const measurable_id.norm
  change (law d).real ((fun ω ↦ walk (streamSteps ω) n) ⁻¹' S) ≤ _
  have hw : Measurable (fun ω : GaussianStream d ↦ walk (streamSteps ω) n) :=
    (vector_walk_measurable n).comp (stream_iid (identityMatrix d)).measurable
  rw [← map_measureReal_apply hw hm,reference_partial,
    map_measureReal_apply (expand n d).continuous.measurable hm]
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (standard_excursion hr d)
  intro x hx
  change r*√n < ‖√n • x‖ at hx
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_comm r] at hx
  exact lt_of_not_ge (fun hn ↦ hx.not_ge (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)))

def cap (d M : ℕ) := 2*((d:ℝ)^3 * √M)

theorem reference_excursion (hd : 2 ≤ d) (hM : 0 < M) :
    (law d).real (streamSteps ⁻¹' (excursionOK M (cap d M))ᶜ) ≤
      4*(d:ℝ)*exp (1/2-(d:ℝ)^3) := by
  have ht : 2*(M:ℝ)*traceVariance streamSteps (law d) ≤ ((d:ℝ)^3*√M)^2 := by
    rw [reference_trace,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),← pow_mul]
    have h₁ : (2:ℝ) ≤ d := by exact_mod_cast hd
    have h₂ : (d:ℝ)^2 ≤ (d:ℝ)^(3*2) :=
      pow_le_pow_right₀ (by linarith only [h₁]) (by decide)
    have h₃ : 2*(d:ℝ) ≤ (d:ℝ)^(3*2) :=
      le_trans (by nlinarith only [h₁]) h₂
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α := ℝ) M))
  exact (irregular_bound (stream_iid (identityMatrix d)) (by positivity) ht).trans
    ((mul_le_mul_of_nonneg_left (endpoint_tail (by positivity : 0 ≤ (d:ℝ)^3) d M)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

theorem reference_crosses (hd : 2 ≤ d) (hM : 0 < M) (hL : (24*d^4)^2 ≤ L)
    (hn : L*M ≤ n) :
    (2:ℝ)^d * (law d).real (streamSteps ⁻¹' crosses n (cap d M)) ≤ 3 := by
  have hz : 0 < n := (Nat.mul_pos (by positivity : 0 < (24*d^4)^2) hM).trans_le
    ((Nat.mul_le_mul_right M hL).trans hn)
  have hp : (0:ℝ) < √n := by positivity
  let v := 3*cap d M
  let u := v/√n
  have hu : 0 ≤ u := by unfold u v cap; positivity
  have hb : 4*(d:ℝ)*u ≤ 1 := by
    unfold u
    rw [← mul_div_assoc,div_le_iff₀ hp,one_mul]
    have hh : (24*(d:ℝ)^4)^2*M ≤ n :=
      by exact_mod_cast (Nat.mul_le_mul_right M hL).trans hn
    have hs := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)] at hs
    unfold v cap
    exact le_trans (le_of_eq (by ring)) hs
  let S := {y : VectorD d | ∀ c, -v ≤ y c}
  have hm : MeasurableSet S := by
    simp only [S,Set.ofPred_forall]
    exact MeasurableSet.iInter
      (fun c ↦ measurableSet_le measurable_const (measurable_pi_apply c))
  have he : expand n d ⁻¹' S = {x | ∀ c, -u ≤ x c} := by
    ext x
    apply forall_congr'
    intro c
    change -v ≤ √n*x c ↔ -(v/√n) ≤ x c
    rw [← neg_div,div_le_iff₀ hp,mul_comm]
  change 2^d * (law d).real ((fun ω ↦ walk (streamSteps ω) n) ⁻¹' S) ≤ 3
  have hw : Measurable (fun ω : GaussianStream d ↦ walk (streamSteps ω) n) :=
    (vector_walk_measurable n).comp (stream_iid (identityMatrix d)).measurable
  rw [← map_measureReal_apply hw hm,reference_partial,
    map_measureReal_apply (expand n d).continuous.measurable hm,he]
  exact standard_upper hu hb

#print axioms reference_excursion
#print axioms reference_crosses
end
end KiwiLean.P5d.High

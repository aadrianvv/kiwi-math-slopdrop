module

public import KiwiLean.R191.EfronStein
public import KiwiLean.R191.PoissonPoincare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# R191 §5: variance for a Poisson sample

The law is the actual countable mixture of the conditional iid laws, with
weights from Mathlib's `poissonMeasure`. We check finiteness of both moments,
not merely the totalized value of a possibly undefined integral. Combining
Efron–Stein within sizes with a discrete Poisson Poincaré inequality across
sizes bounds the variance by twice the intensity times the mean add-one
energy. The latter is expressed as a uniform bound on finite sums.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

noncomputable section

namespace KiwiLean.R191

variable {α : Type*} [MeasurableSpace α] {F : Set α → ℝ}

/-- The distribution of a statistic of a Poisson sample. Conditional on the
size i, take the image of the joint law of i independent draws. -/
def poissonLaw (μ : Measure α) (F : Set α → ℝ) (r : ℝ≥0) : Measure ℝ :=
  Measure.sum fun i : ℕ => poissonMeasure r {i} • (iid μ i).map (sample F i)

/-- The envelope `2^n` is available for *all* face counts, even before
using general position, and is more than sufficient for clipped volumes. -/
def SampleEnvelope (F : Set α → ℝ) : Prop :=
  ∀ (i : ℕ) (u : Fin i → α), |sample F i u| ≤ (2:ℝ)^i

theorem poissonLaw_congr (μ : Measure α) {G : Set α → ℝ}
    (h : ∀ i, sample F i =ᵐ[iid μ i] sample G i) (r : ℝ≥0) :
    poissonLaw μ F r = poissonLaw μ G r := by
  unfold poissonLaw
  exact congrArg Measure.sum (funext fun i => congrArg (fun ν => poissonMeasure r {i} • ν)
    (Measure.map_congr (h i)))

variable (μ : Measure α) [IsProbabilityMeasure μ]

theorem Regular.sample_memLp {i : ℕ} (h : Regular F i) :
    MemLp (sample F i) 2 (iid μ i) := by
  obtain ⟨c,hc⟩ := h.bounded
  exact MemLp.of_bound h.meas.aestronglyMeasurable c (.of_forall hc)

theorem poissonLaw_probability (r : ℝ≥0) (hF : ∀ i, Regular F i) :
    IsProbabilityMeasure (poissonLaw μ F r) := by
  constructor
  rw [poissonLaw, Measure.sum_apply _ MeasurableSet.univ]
  have hi (i : ℕ) :
      (poissonMeasure r {i} • (iid μ i).map (sample F i)) Set.univ =
        ENNReal.ofReal (poissonWeight r i) := by
    rw [Measure.smul_apply, Measure.map_apply (hF i).meas MeasurableSet.univ,
      Set.preimage_univ, measure_univ, smul_eq_mul, mul_one, poissonMeasure_singleton]
    rfl
  simp only [hi]
  rw [← ENNReal.ofReal_tsum_of_nonneg (poissonWeight_nonneg r) (poissonWeight_mass r).summable,
    (poissonWeight_mass r).tsum_eq, ENNReal.ofReal_one]

omit [IsProbabilityMeasure μ] in
private theorem poisson_component_integral (r : ℝ≥0) {i : ℕ} (hF : Regular F i)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂(poissonMeasure r {i} • (iid μ i).map (sample F i))) =
      poissonWeight r i * ∫ z, f (sample F i z) ∂iid μ i := by
  rw [integral_smul_measure, integral_map hF.meas.aemeasurable hf.aestronglyMeasurable,
    smul_eq_mul, poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]
  rfl

omit [IsProbabilityMeasure μ] in
theorem poissonLaw_hasSum (r : ℝ≥0) (hF : ∀ i, Regular F i)
    {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable f (poissonLaw μ F r)) :
    HasSum (fun i => poissonWeight r i * ∫ z, f (sample F i z) ∂iid μ i)
      (∫ x, f x ∂poissonLaw μ F r) := by
  unfold poissonLaw at hi
  exact (hasSum_integral_measure hi).congr_fun fun i =>
    (poisson_component_integral μ r (hF i) hf).symm

theorem poissonLaw_memLp (r : ℝ≥0) (hF : ∀ i, Regular F i) (hb : SampleEnvelope F) :
    MemLp id 2 (poissonLaw μ F r) := by
  rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
  change Integrable (fun x : ℝ => x ^ 2) (poissonLaw μ F r)
  apply integrable_sum_measure
  · intro i
    refine Integrable.smul_measure ?_ (measure_ne_top _ _)
    rw [integrable_map_measure (by fun_prop) (hF i).meas.aemeasurable]
    exact ((hF i).sample_memLp μ).integrable_sq
  · refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      ?_ ((poissonWeight_mass (4*r)).summable.mul_left (Real.exp (3*r)))
    intro i
    rw [poisson_component_integral μ r (hF i) (by fun_prop)]
    have hi : (∫ z, ‖(sample F i z)^2‖ ∂iid μ i) ≤ ((2:ℝ)^i)^2 := by
      have h := integral_mono ((hF i).sample_memLp μ).integrable_sq.norm
        (integrable_const (((2:ℝ)^i)^2)) (fun z => by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hb i z) _)
      simpa only [integral_const,probReal_univ,one_smul] using h
    refine (mul_le_mul_of_nonneg_left hi (poissonWeight_nonneg _ _)).trans_eq ?_
    unfold poissonWeight
    rw [NNReal.coe_mul,NNReal.coe_ofNat,mul_pow,← pow_mul,Nat.mul_comm i, pow_mul,
      show (2:ℝ)^2 = 4 by norm_num,
      show -(r:ℝ) = 3*r + -(4*(r:ℝ)) by ring,Real.exp_add]
    ring

/-- Expected squared size of the add-one change. -/
def gainEnergy (F : Set α → ℝ) (n : ℕ) :=
  ∫ z, gain F n z ^ 2 ∂μ.prod (iid μ n)

theorem mean_increment_sq_le_gainEnergy {n : ℕ} (h₁ : Regular F (n+1)) (h₀ : Regular F n) :
    ((∫ z, sample F (n+1) z ∂iid μ (n+1)) - (∫ z, sample F n z ∂iid μ n))^2 ≤
      gainEnergy μ F n := by
  have hp := (measurePreserving_piFinSuccAbove
    (α := fun _ : Fin (n+1) => α) (fun _ => μ) 0).symm _
  have hf : Integrable (fun z : α × (Fin n → α) => F (insert z.1 (Set.range z.2)))
      (μ.prod (iid μ n)) := by
    have h := hp.integrable_comp_of_integrable ((h₁.sample_memLp μ).integrable one_le_two)
    simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq, Function.comp_def,
      sample, Fin.range_cons] using h
  have hg : Integrable (fun z : α × (Fin n → α) => F (Set.range z.2))
      (μ.prod (iid μ n)) :=
    measurePreserving_snd.integrable_comp_of_integrable ((h₀.sample_memLp μ).integrable one_le_two)
  have hD : MemLp (gain F n) 2 (μ.prod (iid μ n)) :=
    (memLp_two_iff_integrable_sq (hf.sub hg).aestronglyMeasurable).mpr
      (h₁.integrable_gain_sq h₀ μ)
  have hv := variance_nonneg (gain F n) (μ.prod (iid μ n))
  rw [variance_eq_sub hD] at hv
  have hi : (∫ z, gain F n z ∂μ.prod (iid μ n)) =
      (∫ z, sample F (n+1) z ∂iid μ (n+1)) - ∫ z, sample F n z ∂iid μ n := by
    simp only [gain]
    rw [integral_sub hf hg, integral_fun_snd (fun y : Fin n → α => F (Set.range y)),
      probReal_univ,one_smul]
    have he := hp.integral_comp' (sample F (n+1))
    simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq, sample,
      Fin.range_cons] using congrArg (fun x => x - ∫ y, F (Set.range y) ∂iid μ n) he
  rw [← hi]
  exact sub_nonneg.mp hv

/-- Poisson add-one inequality with a factor two. No conditioning or
de-Poissonization bound is assumed. The hypothesis on `B` is an upper
bound on the expected energy, expressed by its increasing finite sums. -/
theorem poisson_variance_of_energy (r : ℝ≥0) (hF : ∀ n, Regular F n)
    (hb : SampleEnvelope F) {B : ℝ}
    (hB : ∀ N, (∑ i ∈ range N, poissonWeight r i * gainEnergy μ F i) ≤ B) :
    variance id (poissonLaw μ F r) ≤ 2 * r * B := by
  let : IsProbabilityMeasure (poissonLaw μ F r) := poissonLaw_probability μ r hF
  let g (i : ℕ) := ∫ z, sample F i z ∂iid μ i
  let S (i : ℕ) := ∫ z, sample F i z ^ 2 ∂iid μ i
  have hg (i : ℕ) : (g (i+1)-g i)^2 ≤ gainEnergy μ F i :=
    mean_increment_sq_le_gainEnergy μ (hF _) (hF _)
  have h₀ : S 0 ≤ g 0 ^ 2 := by simp [S,g,sample]
  have hs (i : ℕ) : S (i+1) - g (i+1)^2 ≤ ((i:ℝ)+1) * gainEnergy μ F i := by
    have h := efronStein μ (hF (i+1)) (hF i)
    rw [variance_eq_sub ((hF _).sample_memLp μ)] at h
    exact h
  have hi := poissonLaw_memLp μ r hF hb
  have hm := (poissonLaw_hasSum μ r hF measurable_id
    (hi.integrable one_le_two)).tendsto_sum_nat
  have hq := (poissonLaw_hasSum μ r hF (f := fun x => x^2)
    (by fun_prop) hi.integrable_sq).tendsto_sum_nat
  have ht := ((poissonWeight_mass r).tendsto_sum_nat.mul hq).sub (hm.pow 2)
  rw [one_mul] at ht
  rw [variance_eq_sub hi]
  refine le_of_tendsto (ht.comp (tendsto_add_atTop_nat 1)) (.of_forall fun N => ?_)
  exact (poisson_mixture_finite r g S _ hg h₀ hs N).trans
    (mul_le_mul_of_nonneg_left (hB N) (by positivity))

end KiwiLean.R191

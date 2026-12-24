module

public import KiwiLean.P5a.Lis
public import KiwiLean.P5a.ClockVariance
public import KiwiLean.P5a.Bernstein
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# Clock comparisons on an independent walk

The increment following a predictable choice has its original law. We lift the
one-step clock bounds to a conditional variance bound and then apply Bernstein
for any finite family of predictable, weighted endpoint comparisons.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
namespace KiwiLean.P5a

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem condExp_fresh_aux {A : Type*} [mA : MeasurableSpace A]
    {X : Ω → A} (hX : Measurable X) {Y : Ω → ℝ} (hY : Measurable[m] Y)
    (hind : IndepFun X Y μ) {f : A × ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun ω => f (X ω, Y ω)) μ) :
    μ[(fun ω => f (X ω, Y ω)) | mA.comap X] =ᵐ[μ]
      fun ω => ∫ x, f (X ω, Y x) ∂μ := by
  have hκ := condDistrib_ae_eq_of_measure_eq_compProd (κ := Kernel.const A (μ.map Y))
    (hX.aemeasurable (μ := μ)) hY.aemeasurable (by
      rw [Measure.compProd_const]
      exact hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable)
  have he := condExp_prod_ae_eq_integral_condDistrib
    hX hY.aemeasurable hf.stronglyMeasurable hi
  filter_upwards [he, ae_of_ae_map hX.aemeasurable hκ] with ω heω hκω
  rw [heω, hκω, Kernel.const_apply, integral_map hY.aemeasurable]
  exact (hf.comp measurable_prodMk_left).aestronglyMeasurable

/-- Freeze the past and integrate only the independent next increment. -/
theorem condExp_fresh {p : MeasurableSpace Ω} (hp : p ≤ m)
    {Y : Ω → ℝ} (hY : Measurable[m] Y)
    (hind : Indep p (MeasurableSpace.comap Y inferInstance) μ)
    {f : Ω × ℝ → ℝ} (hf : Measurable[p.prod inferInstance] f)
    (hi : Integrable (fun ω => f (ω, Y ω)) μ) :
    μ[(fun ω => f (ω, Y ω)) | p] =ᵐ[μ] fun ω => ∫ x, f (ω, Y x) ∂μ := by
  have hid : @Measurable Ω Ω m p id := fun _ hs => hp _ hs
  have hi' : @IndepFun Ω Ω ℝ m p _ id Y μ := by
    change Indep (MeasurableSpace.comap id p) _ μ
    rwa [MeasurableSpace.comap_id]
  have he := @condExp_fresh_aux Ω m μ _ Ω p id hid Y hY hi' f hf hi
  rw [MeasurableSpace.comap_id] at he
  exact he

variable {ℱ : Filtration ℕ m} {n : ℕ} {b : ℝ} {X : ℕ → Ω → ℝ}

/-- A bounded, centered function of the past and a fresh increment defines martingale
differences. The predictable variance is the sum of its frozen second moments. -/
theorem boundedDifferences_fresh
    (hX : ∀ t < n, Measurable[ℱ (t+1)] (X t))
    (hind : ∀ t < n, Indep (ℱ t) (MeasurableSpace.comap (X t) inferInstance) μ)
    (f : ℕ → Ω × ℝ → ℝ)
    (hf : ∀ t < n, Measurable[(ℱ t).prod inferInstance] (f t))
    (hb : ∀ t < n, ∀ ω y, |f t (ω,y)| ≤ b)
    (hc : ∀ t < n, ∀ ω, (∫ x, f t (ω,X t x) ∂μ) = 0) :
    let D := fun t ω => f t (ω,X t ω)
    BoundedDifferences μ ℱ D n b ∧
    ∀ᵐ ω ∂μ, predictableVariance μ ℱ D n ω =
      ∑ t ∈ Finset.range n, ∫ x, f t (ω,X t x) ^ 2 ∂μ := by
  intro D
  have hm : ∀ t < n, Measurable[ℱ (t+1)] (D t) := by
    intro t ht
    have hid : @Measurable Ω Ω (ℱ (t+1)) (ℱ t) id :=
      fun _ hs => ℱ.mono (Nat.le_succ _) _ hs
    exact (hf t ht).comp (hid.prodMk (hX t ht))
  have hD : BoundedDifferences μ ℱ D n b := by
    refine ⟨hm, fun t ht => ae_of_all _ fun ω => hb t ht ω _, ?_⟩
    intro t ht
    have hi : Integrable (D t) μ := by
      refine Integrable.of_bound ((hm t ht).mono (ℱ.le _) le_rfl).aestronglyMeasurable b ?_
      exact ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb t ht ω _
    exact (condExp_fresh (ℱ.le t) ((hX t ht).mono (ℱ.le _) le_rfl)
      (hind t ht) (hf t ht) hi).trans (ae_of_all _ fun ω => hc t ht ω)
  refine ⟨hD, ?_⟩
  have steps : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range n,
      μ[(fun x => D t x ^ 2) | ℱ t] ω = ∫ x, f t (ω,X t x) ^ 2 ∂μ := by
    refine (eventually_all_finset _).mpr fun t ht => ?_
    have ht' := Finset.mem_range.mp ht
    have hi : Integrable (fun x => D t x ^ 2) μ := by
      refine Integrable.of_bound (((hm t ht').mono (ℱ.le _) le_rfl).pow_const 2
        |>.aestronglyMeasurable) (b ^ 2) ?_
      refine ae_of_all _ fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr ((hb t ht' ω _).trans (le_abs_self _))
    exact condExp_fresh (ℱ.le t) ((hX t ht').mono (ℱ.le _) le_rfl) (hind t ht')
      ((hf t ht').pow_const 2) hi
  filter_upwards [steps] with ω hω
  exact Finset.sum_congr rfl hω

private theorem integrable_clockNoise_step {Y : Ω → ℝ} (hY : Integrable Y μ) (x : ℝ) :
    Integrable (fun ω => clockNoise μ Y x (Y ω)) μ :=
  (integrable_const _).sub (((integrable_const x |>.add hY).abs).sub (integrable_const _))

private theorem measurable_clockNoise_step {Y : Ω → ℝ} (hY : Integrable Y μ)
    {α : Type*} {p : MeasurableSpace α} {S : α → ℝ} {A : α → ℤ}
    (hS : Measurable[p] S) (hA : Measurable[p] A) :
    Measurable[p.prod inferInstance] (fun q : α × ℝ =>
      clockNoise μ Y (S q.1 - A q.1) q.2) := by
  have hN : Continuous (fun q : ℝ × ℝ => clockNoise μ Y q.1 q.2) := by
    exact ((lipschitzWith_clock hY).continuous.comp continuous_fst).sub
      ((continuous_fst.add continuous_snd).abs.sub continuous_fst.abs)
  have h : Measurable[p] (fun ω => S ω - A ω) :=
    hS.sub ((measurable_of_countable (fun a : ℤ => (a : ℝ))).comp hA)
  exact hN.measurable.comp ((h.comp measurable_fst).prodMk measurable_snd)

/-- Noise of a comparison between two integer targets chosen using only the past. -/
noncomputable def clockComparison (μ : Measure Ω) (X S : ℕ → Ω → ℝ)
    (A B : ℕ → Ω → ℤ) (t : ℕ) (ω : Ω) : ℝ :=
  clockNoise μ (X t) (S t ω - A t ω) (X t ω) -
    clockNoise μ (X t) (S t ω - B t ω) (X t ω)

/-- For fresh centered increments and predictable endpoints, the actual conditional
variance of the comparison is controlled by the clock mass between the endpoints. -/
theorem clockComparison_boundedDifferences
    (hX : ∀ t < n, Measurable[ℱ (t+1)] (X t))
    (hind : ∀ t < n, Indep (ℱ t) (MeasurableSpace.comap (X t) inferInstance) μ)
    (h₂ : ∀ t < n, MemLp (X t) 2 μ) (h₀ : ∀ t < n, (∫ ω, X t ω ∂μ) = 0)
    (hpos : ∀ t < n, ∀ z : ℝ, |z| ≤ 2 → 1 ≤ clock μ (X t) z)
    {S : ℕ → Ω → ℝ} (hS : ∀ t < n, Measurable[ℱ t] (S t))
    {A B : ℕ → Ω → ℤ} (hA : ∀ t < n, Measurable[ℱ t] (A t))
    (hB : ∀ t < n, Measurable[ℱ t] (B t))
    (hab : ∀ t < n, ∀ ω, A t ω ≤ B t ω)
    (hb : ∀ t < n, ∀ ω, (B t ω : ℝ) - A t ω ≤ b) :
    BoundedDifferences μ ℱ (clockComparison μ X S A B) n (4 * b) ∧
    ∀ᵐ ω ∂μ, predictableVariance μ ℱ (clockComparison μ X S A B) n ω ≤
      ∑ t ∈ Finset.range n, 4 * (1 + ∫ x, X t x ^ 2 ∂μ) *
        ∑ i ∈ Finset.Icc (A t ω) (B t ω), clock μ (X t) (S t ω - i) := by
  let f := fun t (q : Ω × ℝ) =>
    clockNoise μ (X t) (S t q.1 - A t q.1) q.2 -
      clockNoise μ (X t) (S t q.1 - B t q.1) q.2
  have hi : ∀ t < n, Integrable (X t) μ := fun t ht => (h₂ t ht).integrable (by norm_num)
  have hm : ∀ t < n, Measurable[(ℱ t).prod inferInstance] (f t) :=
    fun t ht => (measurable_clockNoise_step (hi t ht) (hS t ht) (hA t ht)).sub
      (measurable_clockNoise_step (hi t ht) (hS t ht) (hB t ht))
  have hsize : ∀ t < n, ∀ ω y, |f t (ω,y)| ≤ 4 * b := by
    intro t ht ω y
    refine (abs_clockNoise_sub_le (hi t ht) _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr (hab t ht ω)))]
    exact mul_le_mul_of_nonneg_left (hb t ht ω) (by norm_num)
  have hcenter : ∀ t < n, ∀ ω, (∫ x, f t (ω, X t x) ∂μ) = 0 := by
    intro t ht ω
    dsimp only [f]
    rw [integral_sub (integrable_clockNoise_step (hi t ht) _) (integrable_clockNoise_step
      (hi t ht) _), integral_clockNoise (hi t ht), integral_clockNoise (hi t ht), sub_self]
  obtain ⟨hd, hv⟩ := boundedDifferences_fresh hX hind f hm hsize hcenter
  refine ⟨hd, ?_⟩
  filter_upwards [hv] with ω hω
  refine hω.trans_le (Finset.sum_le_sum fun t ht => ?_)
  have ht' := Finset.mem_range.mp ht
  simpa only [f] using integral_clockNoise_sub_sq_le (h₂ t ht') (h₀ t ht') (hpos t ht') (S t ω) (hab t ht' ω)

/-- The past before step t, including the position at t. -/
def walkPast (hX : ∀ j, Measurable (X j)) : Filtration ℕ m where
  seq t := ⨆ j < t, MeasurableSpace.comap (X j) inferInstance
  mono' := fun _ _ h => iSup_le fun j => iSup_le fun hj => le_iSup₂_of_le j
    (hj.trans_le h) le_rfl
  le' _ := iSup_le fun j => iSup_le fun _ => (hX j).comap_le

theorem measurable_walkPast (hX : ∀ j, Measurable (X j)) {j t : ℕ} (hj : j < t) :
    Measurable[walkPast hX t] (X j) :=
  (comap_measurable _).mono (le_iSup₂_of_le j hj le_rfl) le_rfl

omit [IsProbabilityMeasure μ] in
theorem walkPast_indep (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ) (t : ℕ) :
    Indep (walkPast hX t) (MeasurableSpace.comap (X t) inferInstance) μ := by
  suffices Indep (⨆ j ∈ {j | j < t}, MeasurableSpace.comap (X j) inferInstance)
      (⨆ j ∈ ({t} : Set ℕ), MeasurableSpace.comap (X j) inferInstance) μ by
    rw [iSup_singleton] at this
    exact this
  exact indep_iSup_of_disjoint (fun j => (hX j).comap_le) hind (by simp)

theorem measurable_position (hX : ∀ j, Measurable (X j)) (t : ℕ) :
    Measurable[walkPast hX t] (fun ω => walk (fun j => X j ω) t) :=
  Finset.measurable_fun_sum _ fun _ hj => measurable_walkPast hX (Finset.mem_range.mp hj)

theorem BoundedDifferences.weight_variance_le {Z W : ℕ → Ω → ℝ}
    (h : BoundedDifferences μ ℱ Z n b) (hw : ∀ t < n, Measurable[ℱ t] (W t))
    (hc : ∀ t < n, ∀ᵐ ω ∂μ, |W t ω| ≤ 1) :
    ∀ᵐ ω ∂μ, predictableVariance μ ℱ (fun t => W t * Z t) n ω ≤
      predictableVariance μ ℱ Z n ω := by
  have steps : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range n,
      W t ω ^ 2 * μ[(fun x => Z t x ^ 2) | ℱ t] ω ≤
        μ[(fun x => Z t x ^ 2) | ℱ t] ω := by
    refine (eventually_all_finset _).mpr fun t ht => ?_
    filter_upwards [hc t (Finset.mem_range.mp ht), condExp_nonneg (m := ℱ t) (μ := μ)
      (f := fun x => Z t x ^ 2) (ae_of_all _ fun _ => sq_nonneg _)] with ω hω hv
    exact mul_le_of_le_one_left hv (by nlinarith [abs_le.mp hω])
  filter_upwards [h.weight_variance hw hc, steps] with ω he hω
  exact he.trans_le (Finset.sum_le_sum hω)

/-- Simultaneous bound for clock comparisons on an independent centered walk. A
policy chooses its endpoints and its weight before the step. Setting the weight
to zero skips the observation. There is no predictability requirement on the
choice of a policy from the finite library. -/
theorem clockComparison_tail {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (hn : 2 ≤ n) (k : ℕ) (hb : 0 < b)
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (h₂ : ∀ t < n, MemLp (X t) 2 μ) (h₀ : ∀ t < n, (∫ ω, X t ω ∂μ) = 0)
    (hpos : ∀ t < n, ∀ z : ℝ, |z| ≤ 2 → 1 ≤ clock μ (X t) z)
    {A B : ι → ℕ → Ω → ℤ} {W : ι → ℕ → Ω → ℝ}
    (hA : ∀ i ∈ s, ∀ t < n, Measurable[walkPast hX t] (A i t))
    (hB : ∀ i ∈ s, ∀ t < n, Measurable[walkPast hX t] (B i t))
    (hW : ∀ i ∈ s, ∀ t < n, Measurable[walkPast hX t] (W i t))
    (hw : ∀ i ∈ s, ∀ t < n, ∀ ω, |W i t ω| ≤ 1)
    (hab : ∀ i ∈ s, ∀ t < n, ∀ ω, A i t ω ≤ B i t ω)
    (hwidth : ∀ i ∈ s, ∀ t < n, ∀ ω, (B i t ω : ℝ) - A i t ω ≤ b) :
    let S := fun t ω => walk (fun j => X j ω) t
    let u := bernsteinBudget s.card n k
    let V := fun i ω => ∑ t ∈ Finset.range n, 4 * (1 + ∫ x, X t x ^ 2 ∂μ) *
      ∑ a ∈ Finset.Icc (A i t ω) (B i t ω), clock μ (X t) (S t ω - a)
    μ.real {ω | ∃ i ∈ s, 2 * √(V i ω * u) + 16 * b * u ≤
      |∑ t ∈ Finset.range n, W i t ω * clockComparison μ X S (A i) (B i) t ω|} ≤
      1 / (n : ℝ) ^ k := by
  intro S u V
  let Z := fun i => clockComparison μ X S (A i) (B i)
  let D := fun i t => W i t * Z i t
  have hD : ∀ i ∈ s, BoundedDifferences μ (walkPast hX) (D i) n (4 * b) ∧
      ∀ᵐ ω ∂μ, predictableVariance μ (walkPast hX) (D i) n ω ≤ V i ω := by
    intro i hi
    have hw' : ∀ t < n, ∀ᵐ ω ∂μ, |W i t ω| ≤ 1 :=
      fun t ht => ae_of_all _ (hw i hi t ht)
    obtain ⟨hZ, hv⟩ := clockComparison_boundedDifferences
      (fun t _ => measurable_walkPast hX (Nat.lt_succ_self t))
      (fun t _ => walkPast_indep hX hind t) h₂ h₀ hpos
      (fun t _ => measurable_position hX t) (hA i hi) (hB i hi) (hab i hi) (hwidth i hi)
    refine ⟨?_, ?_⟩
    · simpa only [one_mul] using hZ.weight (hW i hi) hw'
    · filter_upwards [hZ.weight_variance_le (hW i hi) hw', hv] with ω hω hω'
      exact hω.trans hω'
  have hsim := simultaneous_bernstein_polynomial s hs hn k D (fun _ => 4 * b)
      (fun i hi => (hD i hi).1) (fun _ _ => by positivity)
  have hV := (eventually_all_finset s).mpr (fun i hi => (hD i hi).2)
  have hu : 0 ≤ u := zero_le_one.trans (bernsteinBudget_ge_one (Finset.card_pos.mpr hs) hn k)
  refine le_trans ?_ hsim
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono_ae
  filter_upwards [hV] with ω hω
  rintro ⟨i, hi, hM⟩
  refine ⟨i, hi, le_trans ?_ hM⟩
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hω i hi) hu)) (by norm_num))
    (by ring_nf; exact le_rfl)

end KiwiLean.P5a

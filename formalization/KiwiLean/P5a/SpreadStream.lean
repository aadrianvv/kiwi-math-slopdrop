module

public import KiwiLean.P5a.FineUnion

/-! # Independent future streams and marked windows

A mark is a Borel test on the first K increments of a fresh stream.
The trial finishing at time t+K sees that mark, while a decision at
time t may still integrate over the entire independent stream. -/

@[expose] public section
namespace KiwiLean.P5a.Spread
open Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ProbabilityTheory

set_option maxHeartbeats 1000000

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {a : ℤ → ℝ} {K n H M : ℕ} {A : Set (ℕ → ℝ)}

structure Mark (K : ℕ) (A : Set (ℕ → ℝ)) : Prop where
  meas : MeasurableSet A
  agrees : ∀ x y : ℕ → ℝ, (∀ i < K, x i = y i) → (x ∈ A ↔ y ∈ A)

theorem path_meas {p : MeasurableSpace Ω} {f : Ω → ℕ → ℝ}
    (hf : ∀ i : ℕ, Measurable[p] (fun ω => f ω i)) : Measurable[p] f :=
  Measurable.of_eval hf

theorem measurable_shift (t : ℕ) : Measurable (shift t) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem Mark.revealed (hA : Mark K A) (h : IID X μ) (t : ℕ) :
    MeasurableSet[walkPast h.meas (t+K)] ((shift t ∘ sample X) ⁻¹' A) := by
  let f (ω : Ω) (i : ℕ) := if i < K then X (t+i) ω else 0
  have hm : Measurable[walkPast h.meas (t+K)] f := by
    refine path_meas (fun i => ?_)
    by_cases hi : i < K
    · simpa only [f, ite_eq_left hi] using
        measurable_walkPast h.meas (Nat.add_lt_add_left hi t)
    · simp [f,hi]
  have he : (shift t ∘ sample X) ⁻¹' A = f ⁻¹' A := by
    ext ω
    exact hA.agrees _ _ (by intro i hi; simp [f,hi,shift,sample])
  rw [he]
  exact hA.meas.preimage hm

theorem stream_indep (h : IID X μ) (t : ℕ) :
    Indep (walkPast h.meas t) (MeasurableSpace.comap (shift t ∘ sample X) inferInstance) μ := by
  have hi : Indep (⨆ j ∈ Set.Iio t, MeasurableSpace.comap (X j) inferInstance)
      (⨆ j ∈ Set.Ici t, MeasurableSpace.comap (X j) inferInstance) μ :=
    indep_iSup_of_disjoint (fun j => (h.meas j).comap_le) h.indep
      (Set.disjoint_left.mpr fun i hj hk => not_lt_of_ge (show t ≤ i from hk) (show i < t from hj))
  have he : Measurable[⨆ j ∈ Set.Ici t, MeasurableSpace.comap (X j) inferInstance] (shift t ∘ sample X) := by
    refine path_meas (fun i => ?_)
    change Measurable[⨆ j ∈ Set.Ici t, MeasurableSpace.comap (X j) inferInstance] (X (t+i))
    exact (comap_measurable _).mono
      (le_iSup₂_of_le (t+i) (show t+i ∈ Set.Ici t from Nat.le_add_right _ _) le_rfl) le_rfl
  exact indep_of_indep_of_le_right hi he.comap_le

variable [IsProbabilityMeasure μ]

private theorem condExp_stream_aux {A : Type*} [mA : MeasurableSpace A]
    {X : Ω → A} (hX : Measurable X) {Y : Ω → ℕ → ℝ} (hY : Measurable[m] Y)
    (hind : IndepFun X Y μ) {f : A × (ℕ → ℝ) → ℝ} (hf : Measurable f)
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

/-- Freeze the past and integrate only the independent future stream. -/
theorem condExp_stream {p : MeasurableSpace Ω} (hp : p ≤ m)
    {Y : Ω → ℕ → ℝ} (hY : Measurable[m] Y)
    (hind : Indep p (MeasurableSpace.comap Y inferInstance) μ)
    {f : Ω × (ℕ → ℝ) → ℝ} (hf : Measurable[p.prod inferInstance] f)
    (hi : Integrable (fun ω => f (ω, Y ω)) μ) :
    μ[(fun ω => f (ω, Y ω)) | p] =ᵐ[μ] fun ω => ∫ x, f (ω, Y x) ∂μ := by
  have hid : @Measurable Ω Ω m p id := fun _ hs => hp _ hs
  have hi' : @IndepFun Ω Ω (ℕ → ℝ) m p _ id Y μ := by
    change Indep (MeasurableSpace.comap id p) _ μ
    rwa [MeasurableSpace.comap_id]
  have he := @condExp_stream_aux Ω m μ _ Ω p id hid Y hY hi' f hf hi
  rw [MeasurableSpace.comap_id] at he
  exact he
end KiwiLean.P5a.Spread

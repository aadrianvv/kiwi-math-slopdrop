import KiwiLean.R192.StableBandMatrixReadout
import KiwiLean.R192.MarkedStableLaplace
import Mathlib.Logic.Equiv.Nat

/-!
# R192: actual convergent rank-one series on the common bands

The existing finite marked Poisson transform applies to the
observed prefix. Adding its genuinely independent band pieces
recovers the original intensity exponent. The limit at test
zero rules out divergence of the actual jump-size series.
-/

set_option autoImplicit false

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace KiwiLean.R192.StableBandSummability

open PositiveStableLaw MarkedStableLaplace StableGeometricBands StableBandCoupling
  StableMatrixLaplace FiniteMarkedPoisson FiniteMarkedThinning PaddedMarkedThinning
  MarkedIntensityTransport CountableLaplaceAssembly

variable {A : Type*} [MeasurableSpace A]

/-- The sum is over exactly the tuple length, with no padding values. -/
def observedSum (g : A → ℝ) (z : Sample A) : ℝ := ∑ i : Fin z.1, g (z.2 i)

theorem measurable_observedSum {g : A → ℝ} (gm : Measurable g) :
    Measurable (observedSum g) := by
  intro S hS
  change MeasurableSet[⨅ n : ℕ, MeasurableSpace.map (@Sigma.mk ℕ (fun k : ℕ => Fin k → A) n) _] _
  rw [MeasurableSpace.measurableSet_iInf]
  intro n
  exact (Finset.measurable_sum Finset.univ (fun i : Fin n => fun _ =>
    gm.comp (measurable_pi_apply i))) hS

omit [MeasurableSpace A] in
theorem observedSum_nonneg {g : A → ℝ} (gn : ∀ a, 0 ≤ g a) (z : Sample A) :
    0 ≤ observedSum g z :=
  Finset.sum_nonneg (fun _ _ => gn _)

private def truncate (z : ℕ × (ℕ → A)) : Sample A := ⟨z.1, prefixMarks z.1 z.2⟩

private theorem measurable_truncate : Measurable (truncate (A := A)) := by
  apply measurable_from_prod_countable_right
  intro n
  have packed : Measurable (@Sigma.mk ℕ (fun k : ℕ => Fin k → A) n) :=
    measurable_iff_le_map.mpr (iInf_le _ n)
  exact packed.comp (measurable_prefixMarks n)

theorem truncate_law (ν : Measure A) [IsProbabilityMeasure ν] (r : ℝ≥0) :
    (sampleLaw r ν).map truncate = markedLaw r ν := by
  ext S hS
  rw [Measure.map_apply measurable_truncate hS, sampleLaw, Measure.prod_apply (measurable_truncate hS),
    lintegral_countable', markedLaw, Measure.sum_apply _ hS]
  apply tsum_congr
  intro n
  have packed : Measurable (@Sigma.mk ℕ (fun k : ℕ => Fin k → A) n) :=
    measurable_iff_le_map.mpr (iInf_le _ n)
  have me : Measurable (fun x : ℕ → A => truncate (n,x)) := packed.comp (measurable_prefixMarks n)
  change marksLaw ν ((fun x : ℕ → A => truncate (n,x)) ⁻¹' S) * poissonMeasure r {n} = _
  rw [← Measure.map_apply me hS, Measure.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  change ((marksLaw ν).map ((Sigma.mk n) ∘ prefixMarks n)) S = _
  rw [← Measure.map_map packed (measurable_prefixMarks n), prefixMarks_law]
  rfl

theorem laplace_intensitySample [Nonempty A] (m : Measure A) [IsFiniteMeasure m]
    {g : A → ℝ} (gm : Measurable g) (gn : ∀ a, 0 ≤ g a) :
    (∫ z, Real.exp (-(observedSum g z)) ∂intensitySample m) =
      Real.exp (-(∫ a, 1 - Real.exp (-(g a)) ∂m)) := by
  let rate := (m Set.univ).toNNReal
  have eq : (observedSum g) ∘ truncate = markedSum g := by
    funext z
    exact Fin.sum_univ_eq_sum_range (fun i => g (z.2 i)) z.1
  have measured : Measurable (fun z : Sample A => Real.exp (-(observedSum g z))) :=
    Real.measurable_exp.comp (measurable_observedSum gm).neg
  have norm := normalize_reconstitute m
  change (∫ z, Real.exp (-(observedSum g z)) ∂markedLaw rate (normalize m)) = _
  rw [← truncate_law (normalize m) rate,
    integral_map measurable_truncate.aemeasurable measured.aestronglyMeasurable]
  change (∫ η, Real.exp (-((observedSum g ∘ truncate) η)) ∂sampleLaw rate (normalize m)) = _
  rw [eq, laplace_sampleLaw_intensity rate (normalize m) gm gn, neg_mul]
  conv_rhs =>
    rw [← norm, integral_smul_measure, smul_eq_mul]
  rfl

variable [Nonempty A]

private abbrev bandIndex : ℕ ≃ ℤ := Equiv.intEquivNat.symm

omit [Nonempty A] in
theorem total_supported (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ) :
    ((jumpMeasure α).prod ν).restrict (Ioi (0 : ℝ) ×ˢ (Set.univ : Set A)) =
      (jumpMeasure α).prod ν := by
  apply Measure.restrict_eq_self_of_ae_mem
  change (Ioi (0 : ℝ) ×ˢ (Set.univ : Set A)) ∈ ae ((jumpMeasure α).prod ν)
  rw [mem_ae_iff]
  have eq : (Ioi (0 : ℝ) ×ˢ (Set.univ : Set A))ᶜ = (Ioi (0 : ℝ))ᶜ ×ˢ (Set.univ : Set A) := by
    ext z; simp
  have base : jumpMeasure α ((Ioi (0 : ℝ))ᶜ) = 0 := by
    unfold jumpMeasure
    exact withDensity_absolutelyContinuous _ _ (by
      rw [Measure.restrict_apply measurableSet_Ioi.compl, compl_inter_self, measure_empty])
  rw [eq, Measure.prod_prod, base, zero_mul]

theorem bandArray_Laplace (ν : Measure A) [IsFiniteMeasure ν] (α : ℝ) {r : ℝ}
    (hr : 0 < r) {g : ℝ × A → ℝ} (gm : Measurable g) (gn : ∀ z, 0 ≤ g z)
    (integrable : Integrable (fun z => 1 - Real.exp (-(g z))) ((jumpMeasure α).prod ν)) :
    (∫ η, expNegSum (fun n => observedSum g (η (bandIndex n))) ∂bandArrayLaw ν α hr) =
      Real.exp (-(∫ z, 1 - Real.exp (-(g z)) ∂(jumpMeasure α).prod ν)) := by
  let s (n : ℕ) : Set (ℝ × A) := markedBand (bandBase r) (bandIndex n)
  let J := (jumpMeasure α).prod ν
  let dist (k : ℤ) := intensitySample (bandIntensity ν α hr k)
  let c (n : ℕ) := ∫ z in s n, 1 - Real.exp (-(g z)) ∂J
  have sm (n : ℕ) : MeasurableSet (s n) := measurableSet_markedBand _ _
  have dis : Pairwise (fun i j => Disjoint (s i) (s j)) := by
    intro i j ne
    refine Set.disjoint_left.mpr fun z hi hj => ?_
    exact (Set.disjoint_left.mp ((pairwiseDisjoint_band (bandBase_gt_one hr))
      (fun h => ne (bandIndex.injective h)))) hi.1 hj.1
  have cover : ⋃ n, s n = Ioi (0 : ℝ) ×ˢ (Set.univ : Set A) := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨band_subset_positive (zero_lt_one.trans (bandBase_gt_one hr)) _ hn.1, mem_univ _⟩
    · intro h
      obtain ⟨k, hk⟩ := exists_mem_Ico_zpow h.1 (bandBase_gt_one hr)
      refine ⟨bandIndex.symm k, ?_⟩
      change z.1 ∈ band (bandBase r) (bandIndex (bandIndex.symm k)) ∧ z.2 ∈ Set.univ
      exact ⟨(bandIndex.apply_symm_apply k).symm ▸ hk, mem_univ _⟩
  have sum : HasSum c (∫ z, 1 - Real.exp (-(g z)) ∂J) := by
    have h := hasSum_integral_iUnion sm dis (f := fun z => 1 - Real.exp (-(g z)))
      integrable.integrableOn
    rw [cover, total_supported ν α] at h
    exact h
  have ind : iIndepFun (fun n (η : ℤ → Sample (ℝ × A)) => observedSum g (η (bandIndex n)))
      (bandArrayLaw ν α hr) :=
    (iIndepFun_infinitePi (P := dist) (X := fun _ => observedSum g)
      (fun _ => measurable_observedSum gm)).precomp bandIndex.injective
  have pieces (n : ℕ) :
      (∫ η, Real.exp (-(observedSum g (η (bandIndex n)))) ∂bandArrayLaw ν α hr) =
        Real.exp (-(c n)) := by
    have evalMap : (bandArrayLaw ν α hr).map (fun (η : ℤ → Sample (ℝ × A)) => η (bandIndex n)) =
        dist (bandIndex n) := Measure.infinitePi_map_eval dist _
    have meas : Measurable (fun z : Sample (ℝ × A) => Real.exp (-(observedSum g z))) :=
      Real.measurable_exp.comp (measurable_observedSum gm).neg
    have meval : Measurable (fun η : ℤ → Sample (ℝ × A) => η (bandIndex n)) :=
      measurable_pi_apply (bandIndex n)
    calc
      _ = ∫ z, Real.exp (-(observedSum g z)) ∂((bandArrayLaw ν α hr).map (fun η => η (bandIndex n))) :=
        (integral_map meval.aemeasurable meas.aestronglyMeasurable).symm
      _ = _ := by rw [evalMap]; exact laplace_intensitySample _ gm gn
  rw [← sum.tsum_eq]
  exact laplace_of_independent_pieces
    (fun n => (measurable_observedSum gm).comp (measurable_pi_apply (bandIndex n)))
    (fun _ _ => observedSum_nonneg gn _) ind c sum.summable pieces

/-- The ordinary size series in the actual base band sample is
finite almost surely. Thus geometric reindexing does not rely
on the default value of a divergent real series. -/
theorem bandSize_summable_ae (ν : Measure A) [IsFiniteMeasure ν] {α r : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hr : 0 < r) :
    ∀ᵐ η ∂bandArrayLaw ν α hr, Summable (fun k : ℤ => observedSum (fun z : ℝ × A => mark z.1) (η k)) := by
  let g (z : ℝ × A) := mark z.1
  have gm : Measurable g := measurable_mark.comp measurable_fst
  let X (n : ℕ) (η : ℤ → Sample (ℝ × A)) := observedSum g (η (bandIndex n))
  have ms (n : ℕ) : Measurable (X n) := (measurable_observedSum gm).comp (measurable_pi_apply _)
  have ns (n : ℕ) (η : ℤ → Sample (ℝ × A)) : 0 ≤ X n η :=
    observedSum_nonneg (fun z : ℝ × A => mark_nonneg z.1) (η (bandIndex n))
  have law (c : ℝ) (hc : 0 < c) :
      (∫ η, expNegSum (fun n => c * X n η) ∂bandArrayLaw ν α hr) =
        Real.exp (-(c ^ α * ν.real Set.univ)) := by
    obtain ⟨fi, eq⟩ := jump_decrement_integral ν hα hα₁
      (b := fun _ : A => c) measurable_const (fun _ => hc.le) (integrable_const (c ^ α))
    change (∫ z : ℝ × A, 1 - Real.exp (-(c * g z)) ∂(jumpMeasure α).prod ν) =
      ∫ _ : A, c ^ α ∂ν at eq
    have out := bandArray_Laplace ν α hr (gm.const_mul c)
      (g := fun z => c * g z) (fun z => mul_nonneg hc.le (mark_nonneg z.1)) fi
    have scale (z : Sample (ℝ × A)) :
        observedSum (fun x => c * g x) z = c * observedSum g z := by
      unfold observedSum
      exact (Finset.mul_sum _ _ _).symm
    simpa only [scale, X, eq, integral_const, smul_eq_mul, mul_comm (ν.real Set.univ)] using out
  filter_upwards [summable_ae_of_scaled_laplace hα ms ns law] with η finite
  exact bandIndex.summable_iff.mp finite

/-- Every signed matrix entry has an actual summable real series
almost surely, dominated by the same total jump size. -/
theorem bandEntries_summable_ae {ι : Type*} (ν : Measure A) [IsFiniteMeasure ν] {α r : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hr : 0 < r) (dir : A → ι → ℝ)
    (bounded : ∀ u i, |dir u i| ≤ 1) :
    ∀ᵐ η ∂bandArrayLaw ν α hr, ∀ i j : ι,
      Summable (fun k : ℤ => ∑ l : Fin (η k).1, rankOne dir ((η k).2 l) i j) := by
  filter_upwards [bandSize_summable_ae ν hα hα₁ hr] with η hs
  intro i j
  refine Summable.of_norm_bounded hs (fun k => norm_sum_le_of_le _ (fun l _ => ?_))
  let z := (η k).2 l
  change ‖(dir z.2 i * dir z.2 j) * mark z.1‖ ≤ mark z.1
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (mark_nonneg _)]
  apply mul_le_of_le_one_left (mark_nonneg _)
  calc
    |dir z.2 i| * |dir z.2 j| ≤ |dir z.2 i| :=
      mul_le_of_le_one_right (abs_nonneg _) (bounded _ _)
    _ ≤ 1 := bounded _ _

end KiwiLean.R192.StableBandSummability

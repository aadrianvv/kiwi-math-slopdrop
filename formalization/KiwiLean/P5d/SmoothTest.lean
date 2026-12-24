import KiwiLean.P5d.RawPulse

/-! Bounded measurable tests, and a one-sided deletion certificate
for all possible coordinates. No optimizer is assumed measurable. -/
namespace KiwiLean.P5d.Hybrid
open MeasureTheory Finset KiwiLean.P5d.Haar
noncomputable section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {M W : ℝ} {f : X → ℝ} {g : Y → X}

structure Test (M : ℝ) (f : X → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  bound : ∀ x, f x ≤ M

theorem Test.comp (hf : Test M f) (hg : Measurable g) : Test M (f ∘ g) :=
  ⟨hf.meas.comp hg,fun _ ↦ hf.nonneg _,fun _ ↦ hf.bound _⟩

theorem Test.int (hf : Test M f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ :=
  (integrable_const M).mono' hf.meas.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hf.nonneg x)]; exact hf.bound x)

theorem Test.mean {μ : Measure Y} [IsProbabilityMeasure μ] {F : X × Y → ℝ}
    (h : Test M F) : Test M (fun x ↦ ∫ y, F (x,y) ∂μ) where
  meas := h.meas.stronglyMeasurable.integral_prod_right'.measurable
  nonneg _ := integral_nonneg (fun _ ↦ h.nonneg _)
  bound x := by
    have hi : Test M (fun y ↦ F (x,y)) := h.comp (measurable_const.prodMk measurable_id)
    exact (integral_mono (hi.int μ) (integrable_const M) (fun _ ↦ h.bound _)).trans_eq
      (by rw [integral_const,probReal_univ,one_smul])

theorem Test.sub {h : X → ℝ} (hf : Test M f) (hh : Test M h) (hle : ∀ x, h x ≤ f x) :
    Test M (fun x ↦ f x - h x) :=
  ⟨hf.meas.sub hh.meas,fun x ↦ sub_nonneg.mpr (hle x),
    fun x ↦ (sub_le_self _ (hh.nonneg x)).trans (hf.bound x)⟩

variable {m d : ℕ}

abbrev Coeff (m d : ℕ) := Row m (VectorD d)

structure Priced (M W : ℝ) (F : Coeff m d → ℝ) : Prop extends Test M F where
  del : ∃ D : Idx m → Coeff m d → ℝ,
    (∀ i, Test M (D i)) ∧ (∀ i x, D i x ≤ F x) ∧
    (∀ i x y, Avoid i x y → D i x = D i y) ∧
    ∀ x, (∑ i, (F x - D i x)) ≤ W * F x

theorem Priced.coarse {F : Coeff (m+1) d → ℝ} (hf : Priced M W F) (z : Coeff m d) :
    Priced M W (fun x ↦ F (merge x z)) := by
  let g (x : Coeff m d) := merge x z
  have hg : Measurable g := (merge_measurable _ m).comp (measurable_id.prodMk measurable_const)
  obtain ⟨D,hD,hl,ha,hs⟩ := hf.del
  refine ⟨hf.toTest.comp hg,fun i ↦ D (even i) ∘ g,fun i ↦ (hD _).comp hg,
    fun i x ↦ hl (even i) (g x),?_,?_⟩
  · intro i x y h
    apply ha
    intro j hj
    rcases parity j with he|he
    · have hh : parent j ≠ i := fun hi ↦ hj (he.trans (congrArg even hi))
      unfold g
      rw [he,merge_even,merge_even,h _ hh]
    · unfold g
      rw [he,merge_odd,merge_odd]
  · intro x
    let u (j : Idx (m+1)) := F (g x) - D j (g x)
    change (∑ i, u (even i)) ≤ W * F (g x)
    rw [← sum_image (f := u) even_inj.injOn]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ ↦ sub_nonneg.mpr (hl i _))).trans (hs _)

#print axioms Test.mean
#print axioms Priced.coarse
end
end KiwiLean.P5d.Hybrid

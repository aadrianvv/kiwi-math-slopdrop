import KiwiLean.S0006.Sampling
import KiwiLean.S0006.Coordinates

/-! S0006: the original sampled central/affine plane failure events,
measured under the normalized uniform-in-volume sampling law. The proof uses
outer measure bounds, so measurability of the nonconvexity event is not needed. -/
namespace KiwiLean.S0006
open scoped InnerProductSpace ENNReal
open Set MeasureTheory MeasureTheory.Measure WithLp

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

noncomputable def centralFailure (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Set ((ℝ × F) × (ℝ × F)) :=
  {pq | ¬ Convex ℝ (hourglass (axis F) ∩
    (Submodule.span ℝ ({toLp 2 pq.1,toLp 2 pq.2} : Set (WithLp 2 (ℝ × F))) : Set _))}

noncomputable def affineFailure (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Set ((ℝ × F) × (ℝ × F) × (ℝ × F)) :=
  {pqr | ¬ Convex ℝ (hourglass (axis F) ∩
    (affineSpan ℝ ({toLp 2 pqr.1,toLp 2 pqr.2.1,toLp 2 pqr.2.2} : Set (WithLp 2 (ℝ × F))) : Set _))}

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
lemma good_sample_nonzero (p : ℝ × F) (hp : p ∉ latitudeTail F) : toLp 2 p ≠ 0 := by
  intro h
  have h' : p = 0 := congrArg (ofLp (p:=2)) h
  subst p
  simp [latitudeTail] at hp

lemma good_pair_angle (p q : ℝ × F) (hpq : q ∉ angleCone p) :
    |⟪transUnit (axis F) (toLp 2 p),transUnit (axis F) (toLp 2 q)⟫_ℝ| ≤ 1/10 := by
  rw [transInner_coord]
  by_cases hp : p.2 = 0
  · norm_num [hp]
  by_cases hq : q.2 = 0
  · norm_num [hq]
  have hp' := norm_pos_iff.mpr hp
  have hq' := norm_pos_iff.mpr hq
  have hraw : |⟪p.2,q.2⟫_ℝ| ≤ (1/10:ℝ)*‖p.2‖*‖q.2‖ := le_of_not_gt hpq
  rw [real_inner_smul_left,real_inner_smul_right,abs_mul,abs_mul,abs_inv,abs_inv,
    abs_of_nonneg hp'.le,abs_of_nonneg hq'.le]
  have heq : ‖p.2‖⁻¹*(‖q.2‖⁻¹*|⟪p.2,q.2⟫_ℝ|) = |⟪p.2,q.2⟫_ℝ|/(‖p.2‖*‖q.2‖) := by
    field_simp [hp'.ne',hq'.ne']
  rw [heq]
  apply (div_le_iff₀ (mul_pos hp' hq')).2
  linarith

lemma centralFailure_subset : centralFailure F ⊆
    ((latitudeTail F ×ˢ (univ : Set (ℝ × F))) ∪ ((univ : Set (ℝ × F)) ×ˢ latitudeTail F)) ∪ pairTail F := by
  rintro ⟨p,q⟩ h
  by_contra! h'
  have hp : p ∉ latitudeTail F := fun hm => h' (Or.inl (Or.inl ⟨hm,mem_univ _⟩))
  have hq : q ∉ latitudeTail F := fun hm => h' (Or.inl (Or.inr ⟨mem_univ _,hm⟩))
  have hpq : q ∉ angleCone p := fun hm => h' (Or.inr hm)
  exact h (good_two_section (axis F) axis_unit (good_sample_nonzero p hp) (good_sample_nonzero q hq)
    (coord_height_good p hp) (coord_height_good q hq) (good_pair_angle p q hpq))

noncomputable abbrev latP (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : ℝ≥0∞ :=
  ENNReal.ofReal (latCoeff (Module.finrank ℝ F))
noncomputable abbrev angP (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : ℝ≥0∞ :=
  ENNReal.ofReal (angCoeff (Module.finrank ℝ F))

theorem central_failure_probability : (uniform F).prod (uniform F) (centralFailure F) ≤
    latP F + latP F + angP F := by
  calc
    _ ≤ (uniform F).prod (uniform F) (((latitudeTail F ×ˢ (univ : Set (ℝ × F))) ∪
      ((univ : Set (ℝ × F)) ×ˢ latitudeTail F)) ∪ pairTail F) := measure_mono centralFailure_subset
    _ ≤ (uniform F).prod (uniform F) ((latitudeTail F ×ˢ (univ : Set (ℝ × F))) ∪
      ((univ : Set (ℝ × F)) ×ˢ latitudeTail F)) + (uniform F).prod (uniform F) (pairTail F) := measure_union_le _ _
    _ ≤ ((uniform F).prod (uniform F) (latitudeTail F ×ˢ (univ : Set (ℝ × F))) +
      (uniform F).prod (uniform F) ((univ : Set (ℝ × F)) ×ˢ latitudeTail F)) + angP F :=
      add_le_add (measure_union_le _ _) uniform_pair_angle_tail
    _ ≤ _ := by
      simp only [prod_prod, measure_univ, mul_one, one_mul]
      gcongr <;> exact uniform_latitude_tail

noncomputable def pairTail12 (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Set ((ℝ × F) × (ℝ × F) × (ℝ × F)) :=
  {pqr | pqr.2.1 ∈ angleCone pqr.1}
noncomputable def pairTail13 (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Set ((ℝ × F) × (ℝ × F) × (ℝ × F)) :=
  {pqr | pqr.2.2 ∈ angleCone pqr.1}

noncomputable def latTail1 (F : Type*) [NormedAddCommGroup F] : Set ((ℝ × F) × (ℝ × F) × (ℝ × F)) :=
  latitudeTail F ×ˢ univ
noncomputable def latTail2 (F : Type*) [NormedAddCommGroup F] : Set ((ℝ × F) × (ℝ × F) × (ℝ × F)) :=
  univ ×ˢ (latitudeTail F ×ˢ univ)
noncomputable def latTail3 (F : Type*) [NormedAddCommGroup F] : Set ((ℝ × F) × (ℝ × F) × (ℝ × F)) :=
  univ ×ˢ (univ ×ˢ latitudeTail F)

noncomputable def measureTriple (F : Type*) [NormedAddCommGroup F] [MeasureSpace F] : Measure ((ℝ × F) × (ℝ × F) × (ℝ × F)) :=
  (uniform F).prod ((uniform F).prod (uniform F))

lemma pair12_measurable : MeasurableSet (pairTail12 F) := by
  have hm : Measurable (fun pqr : (ℝ × F) × (ℝ × F) × (ℝ × F) => (pqr.1,pqr.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  exact hm pairTail_measurable
lemma pair13_measurable : MeasurableSet (pairTail13 F) := by
  have hm : Measurable (fun pqr : (ℝ × F) × (ℝ × F) × (ℝ × F) => (pqr.1,pqr.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  exact hm pairTail_measurable

lemma pair12_bound : measureTriple F (pairTail12 F) ≤ angP F := by
  rw [measureTriple,prod_apply pair12_measurable]
  calc
    _ ≤ ∫⁻ p, angP F ∂uniform F := lintegral_mono fun p => by
      have heq : Prod.mk p ⁻¹' pairTail12 F = angleCone p ×ˢ univ := by ext q; simp [pairTail12]
      rw [heq,prod_prod,measure_univ,mul_one]
      exact uniform_angle_tail p
    _ = _ := by simp
lemma pair13_bound : measureTriple F (pairTail13 F) ≤ angP F := by
  rw [measureTriple,prod_apply pair13_measurable]
  calc
    _ ≤ ∫⁻ p, angP F ∂uniform F := lintegral_mono fun p => by
      have heq : Prod.mk p ⁻¹' pairTail13 F = univ ×ˢ angleCone p := by ext q; simp [pairTail13]
      rw [heq,prod_prod,measure_univ,one_mul]
      exact uniform_angle_tail p
    _ = _ := by simp
lemma pair23_bound : measureTriple F ((univ : Set (ℝ × F)) ×ˢ pairTail F) ≤ angP F := by
  rw [measureTriple,prod_prod,measure_univ,one_mul]
  exact uniform_pair_angle_tail

lemma latitude1_bound : measureTriple F (latTail1 F) ≤ latP F := by
  simp only [measureTriple,latTail1,prod_prod,measure_univ,mul_one]
  exact uniform_latitude_tail
lemma latitude2_bound : measureTriple F (latTail2 F) ≤ latP F := by
  simp only [measureTriple,latTail2,prod_prod,measure_univ,mul_one,one_mul]
  exact uniform_latitude_tail
lemma latitude3_bound : measureTriple F (latTail3 F) ≤ latP F := by
  simp only [measureTriple,latTail3,prod_prod,measure_univ,one_mul]
  exact uniform_latitude_tail

lemma affineFailure_subset : affineFailure F ⊆
    (((latTail1 F ∪ latTail2 F) ∪ latTail3 F) ∪ pairTail12 F) ∪ pairTail13 F ∪ ((univ : Set (ℝ × F)) ×ˢ pairTail F) := by
  rintro ⟨p,q,r⟩ h
  by_contra! h'
  have hp : p ∉ latitudeTail F := fun hm => h' (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hm,mem_univ _⟩)))))
  have hq : q ∉ latitudeTail F := fun hm => h' (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨mem_univ _,hm,mem_univ _⟩)))))
  have hr : r ∉ latitudeTail F := fun hm => h' (Or.inl (Or.inl (Or.inl (Or.inr ⟨mem_univ _,mem_univ _,hm⟩))))
  have hpq : q ∉ angleCone p := fun hm => h' (Or.inl (Or.inl (Or.inr hm)))
  have hpr : r ∉ angleCone p := fun hm => h' (Or.inl (Or.inr hm))
  have hqr : r ∉ angleCone q := fun hm => h' (Or.inr ⟨mem_univ _,hm⟩)
  exact h (good_three_affine_section (axis F) axis_unit (good_sample_nonzero p hp) (good_sample_nonzero q hq)
    (good_sample_nonzero r hr) (coord_height_good p hp) (coord_height_good q hq) (coord_height_good r hr)
    (good_pair_angle p q hpq) (good_pair_angle p r hpr) (good_pair_angle q r hqr))

theorem affine_failure_probability : measureTriple F (affineFailure F) ≤
    latP F + latP F + latP F + angP F + angP F + angP F := by
  refine (measure_mono affineFailure_subset).trans ?_
  refine (measure_union_le _ _).trans (add_le_add ?_ pair23_bound)
  refine (measure_union_le _ _).trans (add_le_add ?_ pair13_bound)
  refine (measure_union_le _ _).trans (add_le_add ?_ pair12_bound)
  refine (measure_union_le _ _).trans (add_le_add ?_ latitude3_bound)
  exact (measure_union_le _ _).trans (add_le_add latitude1_bound latitude2_bound)

end KiwiLean.S0006

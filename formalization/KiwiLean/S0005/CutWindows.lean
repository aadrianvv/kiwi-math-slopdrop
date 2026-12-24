import KiwiLean.S0005.CutSegments

/-! S0005. The sigma algebra of increments inside an interval,
and independence from the increments on either side. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

@[instance_reducible] def window (W : ℝ → Ω → ℂ) (a b : ℝ) : MeasurableSpace Ω :=
  ⨆ x : Icc a b, ⨆ y : Icc a b, MeasurableSpace.comap (W x - W y) inferInstance

variable {a b c d : ℝ}

theorem win_diff {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    Measurable[window W a b] (W x - W y) :=
  Measurable.of_comap_le (le_iSup_of_le (⟨x,hx⟩ : Icc a b)
    (le_iSup_of_le (⟨y,hy⟩ : Icc a b) le_rfl))

theorem win_mono (W : ℝ → Ω → ℂ) (h : Icc a b ⊆ Icc c d) :
    window W a b ≤ window W c d :=
  iSup_le (fun x => iSup_le (fun y => (win_diff (W:=W) (h x.2) (h y.2)).comap_le))

theorem win_segment (W : ℝ → Ω → ℂ) (hab : a ≤ b) :
    Measurable[window W a b] (history (segment W a b) 1) := by
  let := window W a b
  apply Measurable.of_eval
  intro r
  let u := max 0 (min (1:ℝ) r)
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  have ht : a+(b-a)*u ∈ Icc a b :=
    ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab) hu.1),
      by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hu.2)]⟩
  exact measurable_const.mul (win_diff (W:=W) ht ⟨le_rfl,hab⟩)

private theorem win_future (W : ℝ → Ω → ℂ) (hab : a < b) :
    window W a b ≤ MeasurableSpace.comap (history (segment W a b) 1) inferInstance := by
  let m := MeasurableSpace.comap (history (segment W a b) 1) inferInstance
  have H (x : Icc a b) : Measurable[m] (W x - W a) := by
    have hu : ((x:ℝ)-a)/(b-a) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr x.2.1) (sub_nonneg.mpr hab.le),
        (div_le_one (sub_pos.mpr hab)).mpr (by linarith [x.2.2])⟩
    have me : Measurable[m] (fun ω => history (segment W a b) 1 ω (((x:ℝ)-a)/(b-a))) :=
      (measurable_pi_apply (X := fun _ : ℝ => ℂ) _).comp (comap_measurable _)
    have e : W x - W a = (fun ω =>
        (Real.sqrt (b-a):ℂ) * history (segment W a b) 1 ω (((x:ℝ)-a)/(b-a))) := by
      funext ω
      rw [history_eval hu,segment,mul_div_cancel₀ _ (sub_pos.mpr hab).ne',add_sub_cancel,
        mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hab)).ne')]
      rfl
    rw [e]
    exact measurable_const.mul me
  refine iSup_le fun x => iSup_le fun y => Measurable.comap_le ?_
  simpa only [sub_sub_sub_cancel_right] using (H x).sub (H y)

private theorem win_past (W : ℝ → Ω → ℂ) (ha : 0 ≤ a) (hbc : b ≤ c) :
    window W a b ≤ MeasurableSpace.comap (history W c) inferInstance := by
  have H (x : Icc a b) : Measurable[MeasurableSpace.comap (history W c) inferInstance] (W x) := by
    have he : W x = (fun ω => history W c ω x) :=
      funext (fun ω => (history_eval ((Icc_subset_Icc ha hbc) x.2) ω).symm)
    rw [he]
    exact (measurable_pi_apply (X := fun _ : ℝ => ℂ) _).comp (comap_measurable _)
  exact iSup_le fun x => iSup_le fun y => ((H x).sub (H y)).comap_le

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem win_le (h : Brownian μ W) (a b : ℝ) : window W a b ≤ mΩ :=
  iSup_le (fun x => iSup_le (fun y => ((h.at_meas x).sub (h.at_meas y)).comap_le))

theorem win_indep (h : Brownian μ W) (ha : 0 ≤ a) (hbc : b ≤ c) (hc : 0 ≤ c)
    (hcd : c < d) (hd : d ≤ 1) : Indep (window W a b) (window W c d) μ :=
  indep_of_indep_of_le (h.future_indep hc hcd hd) (win_past W ha hbc) (win_future W hcd)

omit [IsProbabilityMeasure μ] in
theorem real_indep {m₁ m₂ : MeasurableSpace Ω} {A B : Set Ω} (i : Indep m₁ m₂ μ)
    (a : MeasurableSet[m₁] A) (b : MeasurableSet[m₂] B) :
    μ.real (A ∩ B) = μ.real A * μ.real B := by
  simp only [Measure.real,(i.indepSet_of_measurableSet a b).measure_inter_eq_mul,
    ENNReal.toReal_mul]

open MeasurableSpace in
private theorem sides {m₁ m₂ m₃ : MeasurableSpace Ω} (h₁ : m₁ ≤ mΩ)
    (h₂ : m₂ ≤ mΩ) (h₃ : m₃ ≤ mΩ) (h : Indep m₁ m₂ μ) (k : Indep (m₁ ⊔ m₂) m₃ μ) :
    Indep (m₁ ⊔ m₃) m₂ μ := by
  let P := {S : Set Ω | ∃ A B, MeasurableSet[m₁] A ∧ MeasurableSet[m₃] B ∧ A ∩ B = S}
  have π : IsPiSystem P := by
    rintro _ ⟨A,B,a,b,rfl⟩ _ ⟨C,D,c,d,rfl⟩ _
    exact ⟨_,_,a.inter c,b.inter d,by ext; simp; tauto⟩
  have e : m₁ ⊔ m₃ = generateFrom P := by
    apply le_antisymm
    · apply sup_le
      · exact fun S s => measurableSet_generateFrom ⟨S,univ,s,MeasurableSet.univ,inter_univ _⟩
      · exact fun S s => measurableSet_generateFrom ⟨univ,S,MeasurableSet.univ,s,univ_inter _⟩
    refine generateFrom_le ?_
    rintro _ ⟨A,B,a,b,rfl⟩
    exact ((show m₁ ≤ m₁ ⊔ m₃ from le_sup_left) _ a).inter
      ((show m₃ ≤ m₁ ⊔ m₃ from le_sup_right) _ b)
  refine IndepSets.indep (sup_le h₁ h₃) h₂ π (@isPiSystem_measurableSet Ω m₂) e
    (@generateFrom_measurableSet Ω m₂).symm ?_
  rw [indepSets_iff_singleton_indepSets]
  rintro _ ⟨A,B,a,b,rfl⟩
  apply IndepSets.symm
  rw [indepSets_iff_singleton_indepSets]
  intro C c
  rw [indepSets_singleton_iff,←inter_assoc]
  have aa := (show m₁ ≤ m₁ ⊔ m₂ from le_sup_left) _ a
  have cc := (show m₂ ≤ m₁ ⊔ m₂ from le_sup_right) _ c
  rw [(k.indepSet_of_measurableSet (cc.inter aa) b).measure_inter_eq_mul,
    (k.indepSet_of_measurableSet aa b).measure_inter_eq_mul,
    (h.symm.indepSet_of_measurableSet c a).measure_inter_eq_mul,mul_assoc]

theorem win_sides (h : Brownian μ W) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b < c)
    (hcd : c < d) (hd : d ≤ 1) :
    Indep (window W a b ⊔ window W c d) (window W b c) μ := by
  have hb := ha.trans hab
  refine sides (win_le h _ _) (win_le h _ _) (win_le h _ _)
    (win_indep h ha le_rfl hb hbc (hcd.le.trans hd)) ?_
  exact indep_of_indep_of_le_left (win_indep h ha le_rfl (hb.trans hbc.le) hcd hd)
    (sup_le (win_mono W (Icc_subset_Icc le_rfl hbc.le))
      (win_mono W (Icc_subset_Icc hab le_rfl)))

#print axioms win_sides
end KiwiLean.S0005.Cut
